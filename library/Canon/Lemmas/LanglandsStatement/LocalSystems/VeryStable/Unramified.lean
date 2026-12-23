/-
Isomorphisms with a torsor without infinitesimal automorphisms.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Classification
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowLifts
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.SystemCategory
import Canon.Lemmas.SatakeTheory.VacuumChart.VerticalFields

/-!
# Torsors without infinitesimal automorphisms

A torsor over the ground field whose adjoint bundle has no sections has no automorphisms over
algebras that are the identity modulo an ideal of square zero. So the isomorphisms of it with a
family of torsors, together with the connections on it, are unramified over the parameters of the
family.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.maps_eq_of_ker_cechBase_eq_bot`: automorphisms near
  the identity.
* `LanglandsSpectral.TwoChartSystem.formallyUnramified_inr`: the isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory Limits
open ClassicalLanglands.BunG
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)

attribute [local instance] AffineTorsor.rowsModule

namespace ClassicalLanglands.BunG.TwoChartTorsor.Hom

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ}

/-- Sections over the ground field that are zero are so over all algebras. -/
theorem ker_cechBase_eq_bot {T₀ : TwoChartTorsor H C k} {T : TwoChartTorsor H C R}
    {f : k →ₐ[k] R} (h : Hom f T₀ T) (hc : FDComod.IsComatrix (k := k) c)
    (h₀ : LinearMap.ker (T₀.cechBase c m) = ⊥) : LinearMap.ker (T.cechBase c m) = ⊥ := by
  obtain rfl : f = IsScalarTower.toAlgHom k k R := Subsingleton.elim _ _
  obtain ⟨e, e', -, he⟩ := h.exists_cechEquiv (m := m) hc
  have hi := Module.Flat.lTensor_preserves_injective_linearMap (M := R) (T₀.cechBase c m)
    (LinearMap.ker_eq_bot.1 h₀)
  refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := e.surjective x
  rw [he, LinearEquiv.map_eq_zero_iff] at hx
  rw [hi (hx.trans (map_zero _).symm), map_zero]

variable [Algebra.FiniteType k H] {d : Fin n → Fin n → H}
  {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hb in
/-- A family without infinitesimal automorphisms has no automorphisms near the identity. -/
theorem maps_eq_of_ker_cechBase_eq_bot {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}
    {π : R →ₐ[k] R'} (hπ : Function.Surjective π) (sq : RingHom.ker π.toRingHom ^ 2 = ⊥)
    (q : Hom π T T') (h₀ : LinearMap.ker (T.cechBase (fun i l ↦ antipode k (d l i)) 0) = ⊥)
    (e : Hom (AlgHom.id k R) T T) (he : (q.comp e).maps = q.maps) : e.maps = (id T).maps := by
  have hq := q.isSquareZero hπ sq
  obtain ⟨v₀, hv₀, h₀'⟩ := q.hom₀.exists_twistRow_eq hb hq.sq₀ (e.hom₀.copy fun b ↦ by simp)
    (DFunLike.congr_fun (congrArg (·.1) he))
  obtain ⟨v₁, hv₁, h₁'⟩ := q.hom₁.exists_twistRow_eq hb hq.sq₁ (e.hom₁.copy fun b ↦ by simp)
    (DFunLike.congr_fun (congrArg (·.2.1) he))
  obtain ⟨v, hv, h'⟩ := q.homOverlap.exists_twistRow_eq hb hq.sq (e.homOverlap.copy fun b ↦ by simp)
    (DFunLike.congr_fun (congrArg (·.2.2) he))
  have e₀ (a) : e.map₀ a = a + T.P₀.rowDerivation hb v₀ a := by
    rw [← q.hom₀.twistRow_apply hb hq.sq₀ v₀ hv₀, h₀']
    rfl
  have e₁ (a) : e.map₁ a = a + T.P₁.rowDerivation hb v₁ a := by
    rw [← q.hom₁.twistRow_apply hb hq.sq₁ v₁ hv₁, h₁']
    rfl
  have e₂ (a) : e.map a = a + T.P.rowDerivation hb v a := by
    rw [← q.homOverlap.twistRow_apply hb hq.sq v hv, h']
    rfl
  have k₀ : T.ι₀.mapRows v₀ = v := AffineTorsor.rowDerivation_injective hb _
    (T.ι₀.derivation_ext (fun a ↦ add_left_cancel (a := T.ι₀.toAlgHom a) (by
      rw [← T.ι₀.apply_rowDerivation, ← map_add, ← e₀, ← e₂]
      exact (DFunLike.congr_fun e.comm₀ a).symm)) fun b ↦
        (AffineTorsor.formDerivation_algebraMap _ b).trans
          (AffineTorsor.formDerivation_algebraMap _ b).symm)
  have k₁ : T.ι₁.mapRows v₁ = v := AffineTorsor.rowDerivation_injective hb _
    (T.ι₁.derivation_ext (fun a ↦ add_left_cancel (a := T.ι₁.toAlgHom a) (by
      rw [← T.ι₁.apply_rowDerivation, ← map_add, ← e₁, ← e₂]
      exact (DFunLike.congr_fun e.comm₁ a).symm)) fun b ↦
        (AffineTorsor.formDerivation_algebraMap _ b).trans
          (AffineTorsor.formDerivation_algebraMap _ b).symm)
  have hker : (v₀, v₁) ∈ LinearMap.ker (T.cechBase (fun i l ↦ antipode k (d l i)) 0) := by
    rw [LinearMap.mem_ker, cechBase_apply]
    simp [cech, k₀, k₁]
  have hz : (v₀, v₁) = 0 := (Submodule.mem_bot R).1 (h₀ ▸ hker)
  rw [show v₀ = 0 from congrArg Prod.fst hz] at e₀ k₀
  rw [show v₁ = 0 from congrArg Prod.snd hz] at e₁
  rw [← k₀] at e₂
  refine Prod.ext (AlgHom.ext fun a ↦ ?_) (Prod.ext (AlgHom.ext fun a ↦ ?_) (AlgHom.ext fun a ↦ ?_))
  · exact (e₀ a).trans (show _ = a by simp)
  · exact (e₁ a).trans (show _ = a by simp)
  · exact (e₂ a).trans (show _ = a by simp)

end ClassicalLanglands.BunG.TwoChartTorsor.Hom

/-- A map of algebras is unramified if maps out of its target that agree modulo an ideal of square
zero and on its source are equal. -/
theorem CommAlgCat.formallyUnramified_of_forall {k : Type u} [Field k] {R W : CommAlgCat.{u} k}
    (f : R ⟶ W) (h : ∀ {B : Type u} [CommRing B] [Algebra k B] (I : Ideal B), I ^ 2 = ⊥ →
      ∀ g₁ g₂ : W ⟶ .of k B, f ≫ g₁ = f ≫ g₂ →
        (Ideal.Quotient.mkₐ k I).comp g₁.hom = (Ideal.Quotient.mkₐ k I).comp g₂.hom → g₁ = g₂) :
    f.hom.toRingHom.FormallyUnramified := by
  let _ := f.hom.toRingHom.toAlgebra
  refine Algebra.FormallyUnramified.iff_comp_injective.2 fun B _ _ I hI g₁ g₂ hg ↦ ?_
  let _ : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k R W := .of_algebraMap_eq fun x ↦ (f.hom.commutes x).symm
  have h1 := h I hI (CommAlgCat.ofHom (g₁.restrictScalars k))
    (CommAlgCat.ofHom (g₂.restrictScalars k)) (by
      ext x
      exact (g₁.commutes x).trans (g₂.commutes x).symm)
    (AlgHom.ext fun x ↦ DFunLike.congr_fun hg x)
  exact AlgHom.ext fun x ↦ DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h1) x

namespace LanglandsSpectral.TwoChartSystem

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {E : C.CoordinateFields}

/-- Two maps of algebras that agree along a map of systems are those of maps of systems that do. -/
theorem exists_comp_eq {w P : TwoChartSystem H E} (f : w ⟶ P) {B : CommAlgCat.{u} k}
    {g₁ g₂ : (algebra H E).obj P ⟶ B}
    (h : (algebra H E).map f ≫ g₁ = (algebra H E).map f ≫ g₂) :
    ∃ (T : TwoChartTorsor H C B) (D : T.Connection E) (φ₁ φ₂ : P ⟶ ⟨⟨B, T⟩, D⟩),
      (algebra H E).map φ₁ = g₁ ∧ (algebra H E).map φ₂ = g₂ ∧ f ≫ φ₁ = f ≫ φ₂ := by
  obtain ⟨T, ⟨p₁⟩⟩ := P.toChartFamily.family.exists_hom g₁.hom
  obtain ⟨D, hD⟩ := p₁.exists_carries P.connection
  obtain ⟨p₂, hp₂⟩ := f.1.map.exists_agrees_factor (χ := g₂.hom)
    (congrArg CommAlgCat.Hom.hom h).symm (p₁.comp f.1.map)
  have hp : (p₂.comp f.1.map).maps = (p₁.comp f.1.map).maps :=
    Prod.ext hp₂.2.1 (Prod.ext hp₂.2.2.1 hp₂.2.2.2)
  exact ⟨T, D, ⟨⟨g₁, p₁⟩, hD⟩, ⟨⟨g₂, p₂⟩, .of_comp hp f.2 (hD.comp f.2)⟩, rfl, rfl,
    Subtype.ext (ChartFamily.hom_ext_of_agrees hp₂.symm)⟩

/-- Equal maps of families agree. -/
private theorem agrees_of_eq {x y : ChartFamily H C} {f g : x ⟶ y} (h : f = g) :
    f.map.Agrees g.map :=
  h ▸ TwoChartTorsor.Hom.agrees_rfl _

variable [Algebra.FiniteType k H] {n : ℕ} {d : Fin n → Fin n → H}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {T₀ : TwoChartTorsor H C k}
  {u : StructuredArrow (⟨.of k k, T₀⟩ : ChartFamily H C) (forget H E)} (hu : IsInitial u)
  {w : TwoChartSystem H E} {c : BinaryCofan u.right w} (hc : IsColimit c)

include hu hc in
/-- **Isomorphisms with a torsor without infinitesimal automorphisms are unramified.** -/
theorem formallyUnramified_inr (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (h₀ : LinearMap.ker (T₀.cechBase (fun i l ↦ antipode k (d l i)) 0) = ⊥) :
    ((algebra H E).map c.inr).hom.toRingHom.FormallyUnramified := by
  refine CommAlgCat.formallyUnramified_of_forall _ fun {B} _ _ I hI g₁ g₂ hg hg' ↦ ?_
  obtain ⟨T, D, φ₁, φ₂, rfl, rfl, h⟩ := exists_comp_eq c.inr hg
  refine congrArg (algebra H E).map (BinaryCofan.IsColimit.hom_ext hc ?_ h)
  suffices ht : u.hom ≫ (forget H E).map (c.inl ≫ φ₁) = u.hom ≫ (forget H E).map (c.inl ≫ φ₂) from
    congrArg CommaMorphism.right (hu.hom_ext (StructuredArrow.homMk (c.inl ≫ φ₁) ht :
      u ⟶ StructuredArrow.mk (u.hom ≫ (forget H E).map (c.inl ≫ φ₂)))
        (StructuredArrow.homMk (c.inl ≫ φ₂) rfl))
  set t₁ := u.hom ≫ (forget H E).map (c.inl ≫ φ₁)
  set t₂ := u.hom ≫ (forget H E).map (c.inl ≫ φ₂)
  have hπ := Ideal.Quotient.mkₐ_surjective k I
  obtain ⟨e, he⟩ := t₁.map.exists_agrees_factor (χ := AlgHom.id k B) (Subsingleton.elim _ _) t₂.map
  obtain ⟨T', ⟨q⟩⟩ := T.exists_hom (Ideal.Quotient.mkₐ k I)
  have h1 : (q.comp φ₁.1.map).Agrees (q.comp φ₂.1.map) :=
    c.inr.1.map.agrees_of_comp hg' ((agrees_of_eq (congrArg Subtype.val h)).comp_left q)
  have h2 : (q.comp t₁.map).Agrees (q.comp t₂.map) :=
    h1.comp_right (c.inl.1.map.comp u.hom.map)
  have h3 : (q.comp e).Agrees q := t₁.map.agrees_of_comp (AlgHom.comp_id _)
    ((he.comp_left q).trans h2.symm)
  have h4 : e.maps = (TwoChartTorsor.Hom.id T).maps :=
    TwoChartTorsor.Hom.maps_eq_of_ker_cechBase_eq_bot hb hπ (by
      rw [show RingHom.ker (Ideal.Quotient.mkₐ k I).toRingHom = I from Ideal.mk_ker, hI]) q
      (t₁.map.ker_cechBase_eq_bot (SatakeTheory.CoarseFunctor.isComatrix_antipode_adjoint hb) h₀) e
      (Prod.ext h3.2.1 (Prod.ext h3.2.2.1 h3.2.2.2))
  have h5 : (TwoChartTorsor.Hom.id T).Agrees e := ⟨rfl, congrArg (·.1) h4.symm,
    congrArg (·.2.1) h4.symm, congrArg (·.2.2) h4.symm⟩
  exact ChartFamily.hom_ext_of_agrees (.trans ⟨(AlgHom.id_comp _).symm, (AlgHom.id_comp _).symm,
    (AlgHom.id_comp _).symm, (AlgHom.id_comp _).symm⟩ ((h5.comp_right t₁.map).trans he))

end LanglandsSpectral.TwoChartSystem
