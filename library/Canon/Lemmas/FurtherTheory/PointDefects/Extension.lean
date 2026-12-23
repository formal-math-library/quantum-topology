import Canon.Lemmas.FurtherTheory.DefectMap.MappingCylinder
import Canon.Lemmas.FurtherTheory.PointDefects.ExtendStates
import Canon.Lemmas.FurtherTheory.PointDefects.Fillings
import Canon.Lemmas.FurtherTheory.PointDefects.PointFree

/-!
# Adding points to a defect theory

Let `D` be defect data without labels of points, let the map `h` of defect data add such labels and
nothing else, and let `Z` be a symmetric monoidal functor on the bordisms of `D`.  It extends when
every ball around a point gets a state on its boundary, in such a way that mapping cylinders carry
the states of balls with the same label and sign to each other.

* `FurtherTheory.PointBall h`: the balls around points.
* `FurtherTheory.exists_extension_of_addsPoints`: `Z` extends to the bordisms with points, and the
  balls around points have the given states.
* `FurtherTheory.exists_iso_of_addsPoints`: the extension is unique.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
  FurtherTheory.PointDefects
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe v u w

namespace FurtherTheory

variable {n : ℕ} {D D' : DefectTQFT.DefectData.{u} (n + 1)} {h : DefectMap D D'}

variable (h) in
/-- The balls around points, with boundaries that come from the data without points. -/
structure PointBall where
  /-- The boundary. -/
  sphere : DefectObj D
  /-- The label of the point. -/
  label : D'.Label 0
  /-- The sign of the point. -/
  sign : ℤˣ
  /-- The ball. -/
  ball : DefectBordism (DefectObj.empty D') (h.functor.obj sphere)
  isPointBall : IsPointBall ball label sign

namespace PointBall

/-- A ball around a point as a state on its boundary. -/
def state (j : PointBall h) : 𝟙_ (DefectObj D') ⟶ h.functor.obj j.sphere :=
  j.ball.toHom

theorem pointNumber_state (j : PointBall h) : pointNumber j.state = 1 :=
  pointCount_of_isPointBall j.isPointBall

end PointBall

variable {V : Type w} [Category.{v} V] [MonoidalCategory V]

theorem fillWith_eq_fill {M S : DefectObj D} {N : DefectObj D'} (β : 𝟙_ _ ⟶ h.functor.obj S)
    (v : h.functor.obj (M ⊗ S) ⟶ N) :
    fillWith h.functor β v = fill β (μ h.functor M S ≫ v) := rfl

/-- A morphism that comes from data without points has no points. -/
theorem pointNumber_map [IsEmpty (D.Label 0)] {X Y : DefectObj D} (g : X ⟶ Y) :
    pointNumber (h.functor.map g) = 0 := by
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq g
  refine pointCount_eq_zero.2 fun v x hv => ?_
  obtain ⟨⟨i, y⟩, -, hy⟩ := Option.map_eq_some_iff.1 hv
  obtain rfl : i = 0 := congrArg Sigma.fst hy
  exact isEmptyElim (α := D.Label 0) y

variable [h.AddsPoints]

instance : h.functor.Faithful := ⟨fun e => h.map_injective DefectMap.AddsPoints.injective e⟩

instance : h.functor.EssSurj :=
  ⟨fun X => (h.exists_obj_eq_of_addsPoints X).imp fun _ h => ⟨eqToIso h⟩⟩

/-- A morphism without points comes from the data without points. -/
theorem exists_map_eq {X Y : DefectObj D} (φ : h.functor.obj X ⟶ h.functor.obj Y)
    (hφ : pointNumber φ = 0) : ∃ g : X ⟶ Y, h.functor.map g = φ := by
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq φ
  obtain ⟨W, rfl⟩ := h.exists_bordism_eq_of_addsPoints hφ
  exact ⟨W.toHom, rfl⟩

/-- The bordisms with points are built from those without points and the balls around points. -/
theorem exists_isValue {Z : DefectObj D ⥤ V} [Z.LaxMonoidal]
    (ψ : ∀ j : PointBall h, 𝟙_ V ⟶ Z.obj j.sphere) {M N : DefectObj D}
    (φ : h.functor.obj M ⟶ h.functor.obj N) : ∃ d f, IsValue PointBall.state ψ d φ f := by
  induction hφ : pointNumber φ using Nat.strong_induction_on generalizing M N with
  | _ d ih =>
  obtain rfl | hd := eq_or_ne d 0
  · obtain ⟨g, rfl⟩ := exists_map_eq φ hφ
    exact ⟨0, _, .map g⟩
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq φ
  obtain ⟨L, T, x, ε, v, hT, hv⟩ := exists_eq_fill W (hφ.trans_ne hd)
  obtain ⟨L, rfl⟩ : ∃ L', h.functor.obj L' = L := h.exists_obj_eq_of_addsPoints L
  let j : PointBall h := ⟨L, x, ε, T, hT⟩
  have hv' : W.toHom = fillWith h.functor j.state (δ h.functor M L ≫ v) := by
    rw [fillWith_eq_fill, Functor.Monoidal.μ_δ_assoc, hv]
    rfl
  obtain ⟨e, f, hf⟩ := ih (pointNumber (δ h.functor M L ≫ v)) (by
    rw [← hφ, hv', fillWith_eq_fill, pointNumber_fill, j.pointNumber_state,
      pointNumber_comp (μ _ _ _), pointNumber_of_isIso (μ _ _ _)]
    omega) _ rfl
  rw [hv']
  exact ⟨e + 1, _, .fill j hf⟩

/-- **Uniqueness**: theories with points are isomorphic when they are so on the bordisms without
points, by an isomorphism that respects the states of the balls around points. -/
theorem exists_iso_of_addsPoints {Z Z' : DefectObj D' ⥤ V} [Z.LaxMonoidal] [Z'.LaxMonoidal]
    (e : h.functor ⋙ Z ≅ h.functor ⋙ Z') [NatTrans.IsMonoidal e.hom]
    (he : ∀ j : PointBall h,
      (ε Z ≫ Z.map j.state) ≫ e.hom.app j.sphere = ε Z' ≫ Z'.map j.state) :
    ∃ i : Z ≅ Z', NatTrans.IsMonoidal i.hom ∧ ∀ M, i.hom.app (h.functor.obj M) = e.hom.app M :=
  exists_iso_of_states e he fun φ => exists_isValue _ φ

variable [BraidedCategory V]

/-- Two fillings with balls around points that give one bordism are related. -/
theorem PointBall.exists_of_fillWith_eq {M N : DefectObj D} (j j' : PointBall h)
    (v : h.functor.obj (M ⊗ j.sphere) ⟶ h.functor.obj N)
    (v' : h.functor.obj (M ⊗ j'.sphere) ⟶ h.functor.obj N)
    (hv : fillWith h.functor j.state v = fillWith h.functor j'.state v') :
    ∃ (i : PointBall h) (e' : Iso i.sphere.complex j'.sphere.complex), i.label = j'.label ∧
      i.sign = j'.sign ∧
      ((∃ e : Iso i.sphere.complex j.sphere.complex, i.label = j.label ∧ i.sign = j.sign ∧
        h.functor.map (M ◁ isoHom e) ≫ v = h.functor.map (M ◁ isoHom e') ≫ v') ∨
      ∃ u, v = fillWith h.functor i.state u ∧
        h.functor.map (M ◁ isoHom e') ≫ v' = fillWith h.functor j.state
          (h.functor.map ((α_ M i.sphere j.sphere).hom ≫
            M ◁ (β_ i.sphere j.sphere).hom ≫ (α_ M j.sphere i.sphere).inv) ≫ u)) := by
  rw [fillWith_eq_fill, fillWith_eq_fill] at hv
  obtain ⟨L, T, e', hT, -, hr⟩ := exists_of_fill_eq_fill j.isPointBall j'.isPointBall hv
  obtain ⟨L, rfl⟩ : ∃ L', h.functor.obj L' = L := h.exists_obj_eq_of_addsPoints L
  obtain ⟨k', hk'⟩ := h.exists_map_isoHom_eq DefectMap.AddsPoints.injective e'
  rw [← hk'] at hr
  refine ⟨⟨L, j'.label, j'.sign, T, hT⟩, k', rfl, rfl, ?_⟩
  rcases hr with ⟨hx, hε, e, -, hkv⟩ | ⟨u, hu, hu'⟩
  · obtain ⟨k, hk⟩ := h.exists_map_isoHom_eq DefectMap.AddsPoints.injective e
    refine .inl ⟨k, hx.symm, hε.symm, ?_⟩
    rwa [← hk, μ_natural_right_assoc, μ_natural_right_assoc, cancel_epi (μ h.functor M L)] at hkv
  · refine .inr ⟨δ h.functor (M ⊗ j.sphere) L ≫ δ h.functor M j.sphere ▷ h.functor.obj L ≫ u,
      ?_, ?_⟩
    · rw [fillWith_eq_fill, Functor.Monoidal.μ_δ_assoc, ← comp_fill]
      exact ((Functor.Monoidal.δ_μ_assoc _ _ _ _).symm.trans
        (congrArg (δ h.functor M j.sphere ≫ ·) hu))
    · rw [fillWith_eq_fill, reassoc_of% map_exchange]
      have := comp_fill (δ h.functor M L) j.state (exchange u)
      rw [PointBall.state, ← hu', μ_natural_right_assoc, Functor.Monoidal.δ_μ_assoc] at this
      exact this

/-- **Adding points to a defect theory**: a symmetric monoidal functor on the bordisms without
points extends to those with points, with given states of the balls around points, if mapping
cylinders carry the states of balls with the same label and sign to each other. -/
theorem exists_extension_of_addsPoints [IsEmpty (D.Label 0)] (Z : DefectObj D ⥤ V) [Z.Braided]
    (ψ : ∀ j : PointBall h, 𝟙_ V ⟶ Z.obj j.sphere)
    (hψ : ∀ (i j : PointBall h) (e : Iso i.sphere.complex j.sphere.complex), i.label = j.label →
      i.sign = j.sign → ψ i ≫ Z.map (isoHom e) = ψ j) :
    ∃ (Z' : DefectObj D' ⥤ V) (_ : Z'.Braided) (e : h.functor ⋙ Z' ≅ Z),
      NatTrans.IsMonoidal e.hom ∧
        ∀ j, (ε Z' ≫ Z'.map j.state) ≫ e.hom.app j.sphere = ψ j := by
  refine exists_extension (exists_isValue ψ) fun hf hf' =>
    (IsValue.unique (exists_isValue ψ) (fun g j v hg => ?_) (fun j j' v v' hv => ?_) hf hf').2
  · have := congrArg pointNumber hg
    rw [pointNumber_map, fillWith_eq_fill, pointNumber_fill, j.pointNumber_state] at this
    omega
  · obtain ⟨i, e', hx', hε', hr⟩ := j.exists_of_fillWith_eq j' v v' hv
    refine ⟨i, isoHom e', hψ i j' e' hx' hε', hr.imp_left ?_⟩
    exact fun ⟨e, hx, hε, hv⟩ => ⟨isoHom e, hψ i j e hx hε, hv⟩

end FurtherTheory
