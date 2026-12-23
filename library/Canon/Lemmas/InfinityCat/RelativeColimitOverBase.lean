import Canon.Lemmas.InfinityCat.ConeFillerOver
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.ModuleUnit.LiftsOverAlgebra
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalTransport
import Canon.Lemmas.InfinityCat.RelativeColimit
import Canon.Lemmas.InfinityCat.RelativeConesFibration
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows

/-!
# Colimits relative to a fibrewise projection

Let `r : M ⟶ A` be an isofibration over the nerve of a category, both sides coCartesian over it and `r`
preserving coCartesian edges.  Cones and diagrams over `A` are transported along the coCartesian
edges.  If in each fibre over the nerve the map `r` and a second map form an equivalence onto a product,
then a cone is a colimit relative to `r` as soon as, after each transport, the second map sends
it to a colimit cocone (Lurie, *Higher algebra*, Corollary 4.2.3.5, and *Higher topos theory*,
Proposition 4.3.1.10).

## Main definitions and results

* `InfinityCat.relativeDiagrams.IsTransportEdge`, `InfinityCat.relativeCones.IsTransportEdge`.
* `InfinityCat.hasForwardTransport_relativeDiagrams`,
  `InfinityCat.hasForwardTransport_relativeCones`: the transports.
* `InfinityCat.relativeCones.isInitialOver_toDiagrams_of_components`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A M L : SSet.{u}} {D : Type u} [Category.{0} D] {p : A ⟶ nerve D} {r : M ⟶ A}

/-- An edge of diagrams over `A` all whose parts are coCartesian: a transport of its source. -/
def relativeDiagrams.IsTransportEdge (p : A ⟶ nerve D)
    (e : (relativeDiagrams r L) _⦋1⦌) : Prop :=
  IsCoCartesianEdge p ((pullback.snd _ _ : relativeDiagrams r L ⟶ A).app _ e) ∧
    ∀ l : L _⦋0⦌, IsCoCartesianEdge (r ≫ p) (SSet.yonedaEquiv
      (lift (SSet.const l) (𝟙 _) ≫ relativeDiagrams.diagram (SSet.yonedaEquiv.symm e)))

/-- An edge of cones over `A` all whose parts are coCartesian: a transport of its source. -/
def relativeCones.IsTransportEdge (p : A ⟶ nerve D)
    (e : (relativeCones r L) _⦋1⦌) : Prop :=
  relativeCones.IsCoCartesianPath (SSet.yonedaEquiv.symm e) ∧
    IsCoCartesianEdge p (r.app _ ((pullback.snd _ _ : relativeCones r L ⟶ M).app _ e))

variable (hr : IsIsofibration r) (hp : IsCoCartesianFibration p)
  (hrp : IsCoCartesianFibration (r ≫ p))
  (hmap : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))

include hr hp hrp hmap

/-- Diagrams over `A` are transported along coCartesian edges. -/
theorem hasForwardTransport_relativeDiagrams :
    HasForwardTransport ((pullback.snd _ _ : relativeDiagrams r L ⟶ A) ≫ p)
      (relativeDiagrams.IsTransportEdge p) := by
  intro T K i _ a H g hH hg hg₀ hk
  have := hr.2.2.1
  have := hr.2.1
  have : Mono (L ◁ i) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (mono_iff_injective _).2 fun _ _ h => Prod.ext (congrArg Prod.fst h :)
      ((mono_iff_injective (i.app d)).1 inferInstance (congrArg Prod.snd h :))
  obtain ⟨b, hbp, hbi, hb₀, hbe⟩ := hp.exists_transport_of_mono
    i (relativeDiagrams.base a) H (relativeDiagrams.base g)
    (by rw [hH, relativeDiagrams.base, Category.assoc])
    (by rw [← hg, relativeDiagrams.base, Category.assoc])
    (by rw [relativeDiagrams.base, ← Category.assoc, hg₀]; exact Category.assoc _ _ _)
    (fun k => by
      have h := (hk k).1
      rw [← SSet.yonedaEquiv_comp, Category.assoc] at h
      exact h)
  let sw (T : SSet.{u}) : Δ[1] ⊗ (L ⊗ T) ⟶ L ⊗ (Δ[1] ⊗ T) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  have hb₀' : ∀ d y, b.app d (endSimplex d 0, y) = (relativeDiagrams.base a).app d y := fun d y =>
    congrArg (fun φ : K ⟶ A => φ.app d y) hb₀
  obtain ⟨D, hDr, hDi, hD₀, hDe⟩ := exists_coCartesian_lift_homotopy_of_mono (p := r) (L ◁ i)
    (relativeDiagrams.diagram a) (Δ[1] ◁ snd L K ≫ b) (sw T ≫ relativeDiagrams.diagram g)
    (by
      ext d ⟨l, y⟩
      exact (hb₀' d y).trans (congrArg (fun φ : L ⊗ K ⟶ A => φ.app d (l, y))
        (relativeDiagrams.diagram_comp a)).symm)
    (by
      ext d ⟨t, l, y⟩
      exact (congrArg (fun φ : L ⊗ (Δ[1] ⊗ T) ⟶ A => φ.app d (l, (t, y)))
        (relativeDiagrams.diagram_comp g)).trans
          (congrArg (fun φ : Δ[1] ⊗ T ⟶ A => φ.app d (t, y)) hbi).symm)
    (by
      have e := congrArg relativeDiagrams.diagram hg₀
      rw [relativeDiagrams.diagram_natural, relativeDiagrams.diagram_natural] at e
      refine Eq.trans ?_ e
      ext d ⟨l, y⟩
      rfl)
    (fun k => by
      refine ((isCoCartesianEdge_comp_iff_of_preserves (p := p) hr hmap _).1 ?_).1
      convert (hk k.2).2 k.1 using 2
      rw [Equiv.symm_apply_apply, relativeDiagrams.diagram_natural]
      ext d t
      rfl)
    (fun k _ => by
      obtain ⟨f, hf₁, hfr, hf, -⟩ := exists_isCoCartesianEdge_lift_over (p := p) hr hp hrp hmap
        ((relativeDiagrams.diagram a).app _ k) (cylinderEdge b k.2)
        ((δ_one_cylinderEdge b k.2).trans ((congrArg (fun φ : K ⟶ A => φ.app _ k.2) hb₀).trans
          (congrArg (fun φ : L ⊗ K ⟶ A => φ.app _ k) (relativeDiagrams.diagram_comp a)).symm))
        (hbe k.2)
      refine ⟨f, hf₁, hf, hfr.trans (congrArg SSet.yonedaEquiv ?_)⟩
      ext d t
      rfl)
  let sw' : L ⊗ (Δ[1] ⊗ K) ⟶ Δ[1] ⊗ (L ⊗ K) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  obtain ⟨l, hld, hlb⟩ := relativeDiagrams.exists_hom (p := r) (sw' ≫ D) b (by
    rw [Category.assoc, hDr]
    ext d ⟨l, t, y⟩
    rfl)
  refine ⟨l, ?_, relativeDiagrams.hom_ext ?_ ?_, relativeDiagrams.hom_ext ?_ ?_, fun k => ⟨?_, ?_⟩⟩
  · rw [← hbp, ← hlb, relativeDiagrams.base, Category.assoc]
  · rw [relativeDiagrams.diagram_natural, hld]
    ext d ⟨x, t, y⟩
    exact congrArg (fun φ : Δ[1] ⊗ (L ⊗ T) ⟶ M => φ.app d (t, (x, y))) hDi
  · refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (Δ[1] ◁ i ≫ ·) hlb).trans hbi
  · rw [relativeDiagrams.diagram_natural, hld]
    ext d ⟨x, y⟩
    exact congrArg (fun φ : L ⊗ K ⟶ M => φ.app d (x, y)) hD₀
  · refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (endIncl 0 K ≫ ·) hlb).trans hb₀
  · rw [← SSet.yonedaEquiv_comp, Category.assoc]
    exact (congrArg (fun φ : Δ[1] ⊗ K ⟶ A => IsCoCartesianEdge p (cylinderEdge φ k)) hlb).mpr
      (hbe k)
  · intro x
    have e : SSet.yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫
        relativeDiagrams.diagram (SSet.yonedaEquiv.symm (cylinderEdge l k))) =
        cylinderEdge D (x, k) := by
      rw [Equiv.symm_apply_apply, relativeDiagrams.diagram_natural, hld]
      refine congrArg SSet.yonedaEquiv ?_
      ext d t
      rfl
    rw [e]
    refine (isCoCartesianEdge_comp_iff_of_preserves (p := p) hr hmap _).2 ⟨hDe _, ?_⟩
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hDr]
    refine (congrArg (IsCoCartesianEdge p) (congrArg SSet.yonedaEquiv ?_)).mpr (hbe k)
    ext d t
    rfl

/-- Cones over `A` are transported along coCartesian edges. -/
theorem hasForwardTransport_relativeCones :
    HasForwardTransport
      (relativeCones.toDiagrams r L ≫ (pullback.snd _ _ : relativeDiagrams r L ⟶ A) ≫ p)
      (relativeCones.IsTransportEdge p) := by
  intro T K i _ a H g hH hg hg₀ hk
  have := hr.2.2.1
  have := hr.2.1
  have : Mono (L ◁ i) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (mono_iff_injective _).2 fun _ _ h => Prod.ext (congrArg Prod.fst h :)
      ((mono_iff_injective (i.app d)).1 inferInstance (congrArg Prod.snd h :))
  have hproj : ∀ {T : SSet.{u}} (c : T ⟶ relativeCones r L),
      c ≫ relativeCones.toDiagrams r L ≫ (pullback.snd _ _ : relativeDiagrams r L ⟶ A) ≫ p =
        relativeCones.apex c ≫ r ≫ p := fun c => by
    have e := (relativeCones.base_comp_toDiagrams c) =≫ p
    simpa only [relativeDiagrams.base, Category.assoc] using e
  -- the apexes
  obtain ⟨E, hEq, hEi, hE₀, hEe⟩ := hrp.exists_transport_of_mono i
    (relativeCones.apex a) H (relativeCones.apex g)
    (by rw [hH, hproj])
    (by rw [← hg, hproj])
    (by rw [relativeCones.apex, relativeCones.apex, ← Category.assoc, hg₀, Category.assoc])
    (fun k => by
      refine (isCoCartesianEdge_comp_iff_of_preserves (p := p) hr hmap _).2 ⟨?_, ?_⟩
      · have h := (hk k).1.1
        rw [Equiv.symm_apply_apply] at h
        simpa only [relativeCones.apex, Category.assoc] using h
      · have h := (hk k).2
        rw [← SSet.yonedaEquiv_comp, Category.assoc] at h
        exact h)
  have hE₀' : ∀ d y, E.app d (endSimplex d 0, y) = (relativeCones.apex a).app d y := fun d y =>
    congrArg (fun φ : K ⟶ M => φ.app d y) hE₀
  have hEi' : ∀ d t y, E.app d (t, i.app d y) = (relativeCones.apex g).app d (t, y) :=
    fun d t y => congrArg (fun φ : Δ[1] ⊗ T ⟶ M => φ.app d (t, y)) hEi
  have hcg : ∀ d t y l s, r.app d ((relativeCones.cone g).app d ((l, (t, y)), s)) =
      r.app d ((relativeCones.apex g).app d (t, y)) := fun d t y l s =>
    congrArg (fun φ : (L ⊗ (Δ[1] ⊗ T)) ⊗ Δ[1] ⟶ A => φ.app d ((l, (t, y)), s))
      (relativeCones.cone_comp g)
  have hca : ∀ d y l s, r.app d ((relativeCones.cone a).app d ((l, y), s)) =
      r.app d ((relativeCones.apex a).app d y) := fun d y l s =>
    congrArg (fun φ : (L ⊗ K) ⊗ Δ[1] ⟶ A => φ.app d ((l, y), s)) (relativeCones.cone_comp a)
  have hga : ∀ d y l s, (relativeCones.cone g).app d ((l, (endSimplex d 0, y)), s) =
      (relativeCones.cone a).app d ((l, i.app d y), s) := fun d y l s => by
    have e := congrArg relativeCones.cone hg₀
    rw [relativeCones.cone_natural, relativeCones.cone_natural] at e
    exact congrArg (fun φ : (L ⊗ T) ⊗ Δ[1] ⟶ M => φ.app d ((l, y), s)) e
  have hedge : ∀ (x : (L ⊗ Δ[1] : SSet.{u}) _⦋0⦌) (k : T _⦋0⦌), IsCoCartesianEdge r
      (SSet.yonedaEquiv (lift (lift (SSet.const x.1) (lift (𝟙 Δ[1]) (SSet.const k)))
        (SSet.const x.2) ≫ relativeCones.cone g)) := fun x k => by
    have h := (hk k).1.2 x
    rw [Equiv.symm_apply_apply] at h
    convert h using 2
    ext d t
    rfl
  -- the diagrams
  let sw (T : SSet.{u}) : Δ[1] ⊗ (L ⊗ T) ⟶ (L ⊗ (Δ[1] ⊗ T)) ⊗ Δ[1] :=
    lift (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)))
      (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨D, hDr, hDi, hD₀, hDe⟩ := exists_coCartesian_lift_homotopy_of_mono (p := r) (L ◁ i)
    (ι₀ ≫ relativeCones.cone a) (Δ[1] ◁ snd L K ≫ E ≫ r) (sw T ≫ relativeCones.cone g)
    (by
      ext d ⟨l, y⟩
      exact (congrArg (r.app d) (hE₀' d y)).trans (hca d y l (endSimplex d 0)).symm)
    (by
      ext d ⟨t, l, y⟩
      exact (hcg d t y l _).trans (congrArg (r.app d) (hEi' d t y)).symm)
    (by
      ext d ⟨l, y⟩
      exact hga d y l _)
    (fun k => by
      convert hedge (k.1, stdSimplex.obj₀Equiv.symm 0) k.2 using 2
      ext d t
      rfl)
    (fun k _ => by
      obtain ⟨f, hf₁, hfr, hf, -⟩ := exists_isCoCartesianEdge_lift_over (p := p) hr hp hrp hmap
        ((ι₀ ≫ relativeCones.cone a).app _ k) (r.app _ (cylinderEdge E k.2))
        (by
          rw [← δ_naturality_apply, δ_one_cylinderEdge, hE₀]
          exact (hca (op ⦋0⦌) k.2 k.1 _).symm)
        ((isCoCartesianEdge_comp_iff_of_preserves (p := p) hr hmap _).1 (hEe k.2)).2
      refine ⟨f, hf₁, hf, hfr.trans ?_⟩
      rw [← SSet.yonedaEquiv_comp]
      refine congrArg SSet.yonedaEquiv ?_
      ext d t
      rfl)
  have hD₀' : ∀ d l y, D.app d (endSimplex d 0, (l, y)) =
      (relativeCones.cone a).app d ((l, y), endSimplex d 0) := fun d l y =>
    congrArg (fun φ : L ⊗ K ⟶ M => φ.app d (l, y)) hD₀
  have hDi' : ∀ d t l y, D.app d (t, (l, i.app d y)) =
      (relativeCones.cone g).app d ((l, (t, y)), endSimplex d 0) := fun d t l y =>
    congrArg (fun φ : Δ[1] ⊗ (L ⊗ T) ⟶ M => φ.app d (t, (l, y))) hDi
  -- the cones
  let S : (L ⊗ K : SSet.{u}).Subcomplex := Subcomplex.range (L ◁ i)
  let j : L ⊗ T ⟶ (S : SSet.{u}) := Subcomplex.toRange (L ◁ i)
  have : IsIso j := inferInstance
  have hj : ∀ {d} (b : (S : SSet.{u}).obj d), ∃ l y, b.1 = (l, i.app d y) ∧
      (inv j).app d b = (l, y) := fun {d} b => by
    have e := congrArg (fun φ : (S : SSet.{u}) ⟶ (S : SSet.{u}) => (φ.app d b).1)
      (IsIso.inv_hom_id j)
    exact ⟨((inv j).app d b).1, ((inv j).app d b).2, e.symm, rfl⟩
  let sw₂ : Δ[1] ⊗ ((L ⊗ T) ⊗ Δ[1]) ⟶ (L ⊗ (Δ[1] ⊗ T)) ⊗ Δ[1] :=
    lift (lift (snd _ _ ≫ fst _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _)))
      (snd _ _ ≫ snd _ _)
  obtain ⟨k, hk₀, hk₁, hkS⟩ := exists_homotopyOnEnds S
    (Δ[1] ◁ (inv j ▷ Δ[1]) ≫ sw₂ ≫ relativeCones.cone g) D (Δ[1] ◁ snd L K ≫ E)
    (fun d t b => by
      obtain ⟨l, y, hb, hb'⟩ := hj b
      refine (congrArg (fun w : (L ⊗ T : SSet.{u}).obj d =>
        (relativeCones.cone g).app d ((w.1, (t, w.2)), endSimplex d 0)) hb').trans ?_
      exact (hDi' d t l y).symm.trans (congrArg (fun w => D.app d (t, w)) hb.symm))
    (fun d t b => by
      obtain ⟨l, y, hb, hb'⟩ := hj b
      refine (congrArg (fun w : (L ⊗ T : SSet.{u}).obj d =>
        (relativeCones.cone g).app d ((w.1, (t, w.2)), endSimplex d 1)) hb').trans ?_
      refine (congrArg (fun φ : L ⊗ (Δ[1] ⊗ T) ⟶ M => φ.app d (l, (t, y)))
        (relativeCones.ι₁_cone g)).trans ?_
      exact (hEi' d t y).symm.trans
        (congrArg (fun w : (L ⊗ K : SSet.{u}).obj d => E.app d (t, w.2)) hb.symm))
  have hcases : ∀ {d} (y : (cylinderRim S : SSet.{u}).obj d),
      (∃ (b : (L ⊗ K : SSet.{u}).obj d) (ε : Fin 2),
          y = ⟨(b, endSimplex d ε), end_mem_cylinderRim S d b ε⟩) ∨
        ∃ (b : (S : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d),
          y = ⟨(b.1, t), mem_cylinderRim S b.2 t⟩ := fun {d} y => by
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact Or.inl ⟨y.1.1, i, Subtype.ext (Prod.ext rfl hi)⟩
    · exact Or.inr ⟨⟨y.1.1, h⟩, y.1.2, rfl⟩
  have hkinv : ∀ y : ((L ⊗ K) ⊗ Δ[1] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge r
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (Y := (cylinderRim S : SSet.{u}))
        ⟨y, mem_cylinderRim_zero S y⟩) ≫ k)) := by
    rintro ⟨b, t⟩
    obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases ε
    · convert hDe b using 2
      ext d s
      exact (congrArg (fun w => k.app d (s, w))
        (Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)))).trans (hk₀ d s _)
    · convert ((isCoCartesianEdge_comp_iff_of_preserves (p := p) hr hmap _).1 (hEe b.2)).1 using 2
      ext d s
      exact (congrArg (fun w => k.app d (s, w))
        (Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)))).trans (hk₁ d s _)
  obtain ⟨G, hGk, hG₀, hGr⟩ := exists_lift_homotopy_zero (p := r) (cylinderRim S)
    (mem_cylinderRim_zero S) k (relativeCones.cone a)
    (Δ[1] ◁ (fst _ _ ≫ snd L K) ≫ E ≫ r)
    (by
      ext d y
      rcases hcases y with ⟨⟨l, q⟩, ε, rfl⟩ | ⟨b, t, rfl⟩
      · fin_cases ε
        · exact (hk₀ d _ _).trans (hD₀' d l q)
        · exact (hk₁ d _ _).trans ((hE₀' d q).trans (congrArg (fun φ : L ⊗ K ⟶ M => φ.app d (l, q))
            (relativeCones.ι₁_cone a)).symm)
      · obtain ⟨l, q, hb, hb'⟩ := hj b
        refine (hkS d _ b t).trans ((congrArg (fun w : (L ⊗ T : SSet.{u}).obj d =>
          (relativeCones.cone g).app d ((w.1, (endSimplex d 0, w.2)), t)) hb').trans ?_)
        exact (hga d q l t).trans (congrArg (fun w : (L ⊗ K : SSet.{u}).obj d =>
          (relativeCones.cone a).app d (w, t)) hb.symm))
    (by
      ext d ⟨s, y⟩
      rcases hcases y with ⟨⟨l, q⟩, ε, rfl⟩ | ⟨b, t, rfl⟩
      · fin_cases ε
        · exact (congrArg (r.app d) (hk₀ d s _)).trans
            (congrArg (fun φ : Δ[1] ⊗ (L ⊗ K) ⟶ A => φ.app d (s, (l, q))) hDr)
        · exact congrArg (r.app d) (hk₁ d s _)
      · obtain ⟨l, q, hb, hb'⟩ := hj b
        refine (congrArg (r.app d) ((hkS d s b t).trans (congrArg (fun w : (L ⊗ T : SSet.{u}).obj d =>
          (relativeCones.cone g).app d ((w.1, (s, w.2)), t)) hb'))).trans ?_
        exact (hcg d s q l t).trans ((congrArg (r.app d) (hEi' d s q)).symm.trans
          (congrArg (fun w : (L ⊗ K : SSet.{u}).obj d => r.app d (E.app d (s, w.2))) hb.symm)))
    (by
      ext d ⟨⟨l, q⟩, t⟩
      exact (hca d q l t).trans (congrArg (r.app d) (hE₀' d q)).symm)
    (fun m b _ _ => hkinv _)
  have hG : ∀ d s (y : (cylinderRim S : SSet.{u}).obj d), G.app d (s, y.1) = k.app d (s, y) :=
    fun d s y => congrArg (fun φ : Δ[1] ⊗ (cylinderRim S : SSet.{u}) ⟶ M => φ.app d (s, y)) hGk
  obtain ⟨c, hcone, hapex⟩ := relativeCones.exists_hom (p := r) (T := Δ[1] ⊗ K)
    (lift (fst _ _ ≫ snd _ _ ≫ fst _ _)
      (lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ snd _ _)) (snd _ _)) ≫ G) E
    (by
      ext d ⟨l, t, q⟩
      exact (hG d t ⟨_, end_mem_cylinderRim S d (l, q) 1⟩).trans (hk₁ d t _))
    (by
      rw [Category.assoc, hGr]
      ext d ⟨⟨l, t, q⟩, s⟩
      rfl)
  refine ⟨c, ?_, relativeCones.hom_ext ?_ ?_, relativeCones.hom_ext ?_ ?_, fun q => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [hproj, hapex, hEq]
  · rw [relativeCones.cone_natural, hcone]
    ext d ⟨⟨l, t, y⟩, s⟩
    refine (hG d t ⟨_, mem_cylinderRim S (b := (l, i.app d y)) ⟨(l, y), rfl⟩ s⟩).trans ?_
    refine (hkS d t ⟨(l, i.app d y), ⟨(l, y), rfl⟩⟩ s).trans ?_
    let ly : (L ⊗ T : SSet.{u}).obj d := (l, y)
    have hx : (inv j).app d ⟨(l, i.app d y), ⟨ly, rfl⟩⟩ = ly :=
      (congrArg ((inv j).app d) (Subtype.ext rfl : _ = j.app d ly)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id j) d) ly)
    exact (congrArg (fun w : (L ⊗ T : SSet.{u}).obj d =>
      (relativeCones.cone g).app d ((w.1, (t, w.2)), s)) hx).trans rfl
  · rw [relativeCones.apex, Category.assoc]
    exact (congrArg (Δ[1] ◁ i ≫ ·) hapex).trans hEi
  · rw [relativeCones.cone_natural, hcone]
    exact (congrArg (fun φ : (L ⊗ K) ⊗ Δ[1] ⟶ M => φ) hG₀)
  · rw [relativeCones.apex, Category.assoc]
    exact (congrArg (endIncl 0 K ≫ ·) hapex).trans hE₀
  · rw [Equiv.symm_apply_apply]
    refine (congrArg (IsCoCartesianEdge r) (congrArg SSet.yonedaEquiv ?_)).mpr
      ((isCoCartesianEdge_comp_iff_of_preserves (p := p) hr hmap _).1 (hEe q)).1
    rw [relativeCones.apex, Category.assoc]
    exact congrArg (lift (𝟙 Δ[1]) (SSet.const q) ≫ ·) hapex
  · rintro ⟨x, t⟩
    rw [Equiv.symm_apply_apply]
    convert hkinv ((x, q), t) using 2
    ext d s
    refine Eq.trans ?_ (hG d s _)
    exact congrArg (fun φ : (L ⊗ (Δ[1] ⊗ K)) ⊗ Δ[1] ⟶ M => φ.app d
      ((L.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x,
        (s, K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op q)),
          (Δ[1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op t)) hcone
  · rw [← SSet.yonedaEquiv_comp, Category.assoc]
    refine (congrArg (IsCoCartesianEdge p) ?_).mpr ((isCoCartesianEdge_comp_iff_of_preserves (p := p) hr hmap _).1 (hEe q)).2
    rw [← SSet.yonedaEquiv_comp]
    exact congrArg (fun φ : Δ[1] ⊗ K ⟶ M =>
      SSet.yonedaEquiv ((lift (𝟙 Δ[1]) (SSet.const q) ≫ φ) ≫ r)) hapex

/-- **A cone is a colimit relative to `r`** when in each transport some second map, forming with
`r` an equivalence of the fibre onto a product, sends it to a colimit cocone. -/
theorem relativeCones.isInitialOver_toDiagrams_of_components
    (z : (relativeCones r L) _⦋0⦌)
    (hz : ∀ (z' : (relativeCones r L) _⦋0⦌) (e : Edge z z'),
      relativeCones.IsTransportEdge p e.edge →
      ∀ s : (nerve D) _⦋0⦌, (r ≫ p).app _ (relativeCones.apexAt z') = s →
        ∃ (U : SSet.{u}) (_ : Quasicategory U) (F : (fibre (r ≫ p) s : SSet.{u}) ⟶ U),
          IsEquivalence (lift (fibreMap r rfl s) F) ∧
          ∀ (h : L ⊗ Δ[1] ⟶ (fibre (r ≫ p) s : SSet.{u}))
            (x : (fibre (r ≫ p) s : SSet.{u}) _⦋0⦌),
            h ≫ (fibre (r ≫ p) s).ι = relativeCones.coneAt z' → x.1 = relativeCones.apexAt z' →
              IsColimitCocone (h ≫ F) (F.app _ x)) :
    IsInitialOver (relativeCones.toDiagrams r L) z := by
  have := hr.2.2.1
  have := hr.2.1
  have := hp.1
  have := hrp.1
  have hdeg : ∀ y, relativeCones.IsTransportEdge p ((relativeCones r L).σ 0 y) := fun y => by
    have hc : ∀ {X : SSet.{u}} (x : X _⦋0⦌),
        SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) = X.σ 0 x := fun {X} x => by
      refine Eq.trans ?_ (congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map ψ.op x)
        (SimplexCategory.eq_const_to_zero _).symm)
      rfl
    have e : SSet.yonedaEquiv.symm ((relativeCones r L).σ 0 y) = SSet.const y :=
      SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (hc y).symm)
    refine ⟨⟨?_, fun w => ?_⟩, ?_⟩
    · rw [e, relativeCones.apex, SSet.const_comp, hc]
      exact isCoCartesianEdge_σ_zero' inferInstance _
    · rw [e]
      let φ : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ M :=
        MonoidalClosed.uncurry (SSet.const y ≫ pullback.fst _ _)
      let c₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
      have hφ : (L ⊗ Δ[1]) ◁ c₀ ≫ φ = φ := by
        rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc c₀, SSet.comp_const]
      let w₀ : ((L ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋0⦌ := (w, stdSimplex.obj₀Equiv.symm 0)
      have e' : lift (SSet.const w) (𝟙 Δ[1]) ≫ φ = SSet.const (φ.app _ w₀) := by
        rw [← hφ, lift_whiskerLeft_assoc, Category.id_comp, hφ]
        ext d s
        exact NatTrans.naturality_apply φ (SimplexCategory.const d.unop ⦋0⦌ 0).op w₀
      rw [e', hc]
      exact isCoCartesianEdge_σ_zero' inferInstance _
    · rw [σ_naturality_apply, σ_naturality_apply]
      exact isCoCartesianEdge_σ_zero' inferInstance _
  have := innerFibration_toDiagrams (p := r) (L := L)
  have := quasicategory_relativeDiagrams (p := r) (L := L)
  refine isInitialOver_of_isFibrewiseInitialOver (hasForwardTransport_relativeCones hr hp hrp hmap)
    (hasForwardTransport_relativeDiagrams hr hp hrp hmap) hdeg (fun e he => ⟨?_, fun l => ?_⟩) fun z' e he => ?_
  · refine (congrArg (IsCoCartesianEdge p) ?_).mpr he.2
    have h := congrArg SSet.yonedaEquiv
      (relativeCones.base_comp_toDiagrams (p := r) (L := L) (SSet.yonedaEquiv.symm e))
    simpa only [relativeDiagrams.base, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h
  · have h : SSet.yonedaEquiv.symm ((relativeCones.toDiagrams r L).app _ e) =
        SSet.yonedaEquiv.symm e ≫ relativeCones.toDiagrams r L :=
      SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
        (((SSet.yonedaEquiv_comp _ _).trans
          (congrArg ((relativeCones.toDiagrams r L).app _) (Equiv.apply_symm_apply _ _))).symm))
    rw [h, relativeCones.diagram_comp_toDiagrams]
    refine (isCoCartesianEdge_comp_iff_of_preserves (p := p) hr hmap _).2 ⟨?_, ?_⟩
    · convert he.1.2 (l, stdSimplex.obj₀Equiv.symm 0) using 2
      ext d t
      rfl
    · refine (congrArg (IsCoCartesianEdge p) ?_).mpr he.2
      rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, relativeCones.cone_comp,
        ι₀_fst_assoc, lift_snd_assoc, Category.id_comp]
      simp only [relativeCones.apex, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  -- inside a fibre
  intro n σ τ hστ hσ₀ hτ
  let s : (nerve D) _⦋0⦌ := ((pullback.snd _ _ : relativeDiagrams r L ⟶ A) ≫ p).app _
    ((relativeCones.toDiagrams r L).app _ z')
  change _ = SSet.const s at hτ
  let Y : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let v : Δ[n + 1] ⟶ A := relativeDiagrams.base τ
  have hv : v ≫ p = SSet.const s := (Category.assoc _ _ _).trans hτ
  have hev : relativeCones.apex σ ≫ r = ∂Δ[n + 1].ι ≫ v := by
    rw [← relativeCones.base_comp_toDiagrams, hστ]
    exact Category.assoc _ _ _
  have hap : relativeDiagrams.diagram τ ≫ r = snd _ _ ≫ v := relativeDiagrams.diagram_comp τ
  have hG₀ : ι₀ ≫ relativeCones.cone σ = L ◁ ∂Δ[n + 1].ι ≫ relativeDiagrams.diagram τ := by
    rw [← relativeCones.diagram_comp_toDiagrams, hστ, relativeDiagrams.diagram_natural]
  have ha : relativeDiagrams.diagram τ ≫ r ≫ p = SSet.const s := by
    rw [← Category.assoc, hap, Category.assoc, hv, SSet.comp_const]
  have he' : relativeCones.apex σ ≫ r ≫ p = SSet.const s := by
    rw [← Category.assoc (relativeCones.apex σ), hev, Category.assoc, hv, SSet.comp_const]
  have hG : relativeCones.cone σ ≫ r ≫ p = SSet.const s := by
    rw [← Category.assoc (relativeCones.cone σ), relativeCones.cone_comp σ, Category.assoc,
      Category.assoc, Category.assoc, he', SSet.comp_const, SSet.comp_const]
  let a' : L ⊗ Δ[n + 1] ⟶ (fibre (r ≫ p) s : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ ha)
  let e' : Y ⟶ (fibre (r ≫ p) s : SSet.{u}) := Subcomplex.lift _ (range_le_fibre _ _ _ he')
  let G' : (L ⊗ Y) ⊗ Δ[1] ⟶ (fibre (r ≫ p) s : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hG)
  let v' : Δ[n + 1] ⟶ (fibre p s : SSet.{u}) := Subcomplex.lift v (range_le_fibre _ _ _ hv)
  obtain ⟨U, _, F, hE, hgood⟩ := hz z' e he s (by
    have h := congrArg (fun φ : relativeCones r L ⟶ nerve D => φ.app _ z')
      (show relativeCones.toDiagrams r L ≫ (pullback.snd _ _ : relativeDiagrams r L ⟶ A) ≫ p =
        pullback.snd _ _ ≫ r ≫ p from by
          have e := (relativeCones.base_comp_toDiagrams (𝟙 (relativeCones r L))) =≫ p
          simpa [relativeDiagrams.base, relativeCones.apex] using e)
    exact h.symm)
  have : InnerFibration (fibreMap (p := r ≫ p) (q := p) r rfl s) := innerFibration_fibreMap p r s
  have : Quasicategory (fibre p s : SSet.{u}) := inferInstance
  have hx := hgood ((lift (𝟙 L) (SSet.const (boundaryVertex n 0)) ▷ Δ[1]) ≫ G')
    (e'.app _ (boundaryVertex n 0))
    (by rw [← hσ₀, relativeCones.coneAt_app]; rfl)
    (by rw [← hσ₀]; rfl)
  obtain ⟨l, w, hlG, hwe, hl₀, hl₁, hwv, hlv⟩ := hE.exists_cone_filler_over a' v' G' e'
    (by rw [← cancel_mono (fibre p s).ι]; exact hap)
    (by rw [← cancel_mono (fibre p s).ι]; exact hev)
    (by
      rw [← cancel_mono (fibre p s).ι]
      refine (relativeCones.cone_comp σ).trans ?_
      exact congrArg (fun φ => fst _ _ ≫ snd L Y ≫ φ) hev)
    (by rw [← cancel_mono (fibre (r ≫ p) s).ι]; exact hG₀)
    (by rw [← cancel_mono (fibre (r ≫ p) s).ι]; exact relativeCones.ι₁_cone σ)
    (by rwa [← Category.assoc])
  have hwr : (w ≫ (fibre (r ≫ p) s).ι) ≫ r = v :=
    congrArg (fun φ : Δ[n + 1] ⟶ (fibre p s : SSet.{u}) => φ ≫ (fibre p s).ι) hwv
  obtain ⟨c, hcone, hapex⟩ := relativeCones.exists_hom (p := r) (l ≫ (fibre (r ≫ p) s).ι)
    (w ≫ (fibre (r ≫ p) s).ι) (by rw [← Category.assoc, hl₁, Category.assoc])
    (by
      rw [hwr]
      exact congrArg (fun φ : (L ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ (fibre p s : SSet.{u}) =>
        φ ≫ (fibre p s).ι) hlv)
  refine ⟨c, relativeCones.hom_ext ?_ ?_, relativeDiagrams.hom_ext ?_ ?_⟩
  · rw [relativeCones.cone_natural, hcone, reassoc_of% hlG]
    rfl
  · rw [relativeCones.apex, Category.assoc]
    refine (congrArg (∂Δ[n + 1].ι ≫ ·) hapex).trans ?_
    rw [reassoc_of% hwe]
    rfl
  · rw [relativeCones.diagram_comp_toDiagrams, hcone, reassoc_of% hl₀]
    rfl
  · rw [relativeCones.base_comp_toDiagrams, hapex, hwr]

end InfinityCat
