/-
The codimension of the connections on a torsor among the local systems.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Dimension
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.ConstantSections
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.IsomorphismSpace
import Canon.Lemmas.RingTheory.FirstOrderNeighbourhood

/-!
# The codimension of the connections on a torsor

Let `T₀` be a torsor on two charts. In a family of torsors with connection the condition that the
torsor is `T₀` has at most as many equations as `T₀` has first-order deformations: a first-order
neighbourhood of a member with the torsor `T₀` has a class in them, and where it vanishes the
neighbourhood consists of connections on `T₀`.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_class`: the class of a deformation.
* `LanglandsSpectral.TwoChartSystem.finrank_cotangent_le`: the codimension.
-/

noncomputable section

open CategoryTheory Limits TensorProduct Module
open ClassicalLanglands.BunG
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- The dimension of a quotient for two equal actions of the scalars. -/
private theorem finrank_quotient_congr {k M : Type u} [Field k] [AddCommGroup M]
    {i₁ i₂ : Module k M} (h : ∀ (t : k) (m : M), i₁.smul t m = i₂.smul t m)
    {N₁ : @Submodule k M _ _ i₁} {N₂ : @Submodule k M _ _ i₂} (hN : ∀ m, m ∈ N₁ ↔ m ∈ N₂) :
    @finrank k (M ⧸ N₁) _ _ (@Submodule.Quotient.module _ _ _ _ i₁ N₁) =
      @finrank k (M ⧸ N₂) _ _ (@Submodule.Quotient.module _ _ _ _ i₂ N₂) := by
  obtain rfl : i₁ = i₂ := Module.ext (funext fun t ↦ funext (h t))
  obtain rfl : N₁ = N₂ := SetLike.ext hN
  rfl

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H M : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {T₀ : TwoChartTorsor H C k} [Algebra.FiniteType k H] {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
  [IsCentralScalar k M] [Module.Finite k M]

/-- **The class of a first-order deformation of a torsor**: the deformation is constant where it
vanishes. -/
theorem Hom.exists_class [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ)
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    {T : TwoChartTorsor H C (TrivSqZeroExt k M)} (q : Hom (TrivSqZeroExt.fstHom k k M) T T₀) :
    ∃ t : M ⊗[k] (T₀.P.rows (fun i l ↦ antipode k (d l i)) ⧸
        LinearMap.range (T₀.cech (fun i l ↦ antipode k (d l i)) 0)),
      ∀ {N : Type u} [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
        [Module.Finite k N] {φ : M →ₗ[k] N} {T' : TwoChartTorsor H C (TrivSqZeroExt k N)}
        (D : Hom (TrivSqZeroExt.map φ) T T') {q' : Hom (TrivSqZeroExt.fstHom k k N) T' T₀},
        (q'.comp D).maps = q.maps → φ.rTensor _ t = 0 →
          ∃ s : Hom (TrivSqZeroExt.inlAlgHom k k N) T₀ T',
            (q'.comp s).maps = (Hom.id T₀).maps := by
  refine (T₀.exists_classes b hb hμ).elim fun κ hκ ↦
    ⟨κ M T q, fun {N} _ _ _ _ _ {φ T'} D {q'} hq h₀ ↦ ?_⟩
  obtain ⟨E, ⟨s⟩⟩ := T₀.exists_hom (TrivSqZeroExt.inlAlgHom k k N)
  obtain ⟨r, hr⟩ := s.exists_factor (χ := TrivSqZeroExt.fstHom k k N)
    (AlgHom.ext fun z ↦ (TrivSqZeroExt.fst_inl N z).symm) (Hom.id T₀)
  obtain ⟨g, hg⟩ := s.exists_factor (χ := TrivSqZeroExt.map (0 : N →ₗ[k] N))
    (AlgHom.ext fun z ↦ by simp) s
  have hrg : (r.comp g).maps = r.maps := s.maps_eq_of_comp (e₁ := r.comp g) (e₂ := r)
    (AlgHom.ext fun z ↦ by simp) (Hom.maps_comp_congr (h₁ := g.comp s) (e₁ := r) hg rfl)
  have hE : κ N E r = 0 := (hκ.2 N N 0 E E r r g (DFunLike.congr_fun (congrArg Prod.fst hrg))
    (DFunLike.congr_fun (congrArg (·.2.1) hrg))).trans
      (LinearMap.congr_fun (LinearMap.rTensor_zero _) _)
  have hT' : κ N T' q' = 0 := (hκ.2 M N φ T T' q q' D (DFunLike.congr_fun (congrArg Prod.fst hq))
    (DFunLike.congr_fun (congrArg (·.2.1) hq))).trans h₀
  obtain ⟨δ, h₁, h₂⟩ := ((hκ.1 N).2 E T' r q').1 (hE.trans hT'.symm)
  exact ⟨(δ.comp s).copy (AlgHom.id_comp _).symm,
    (Hom.maps_comp_congr (h₁ := s) (e₁ := q'.comp δ) (e₂ := r) rfl
      (Hom.maps_ext (AlgHom.comp_id _) h₁ h₂)).trans hr⟩

end ClassicalLanglands.BunG.TwoChartTorsor

namespace LanglandsSpectral.TwoChartSystem

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {E : C.CoordinateFields} {T₀ : TwoChartTorsor H C k}
  {u : StructuredArrow (⟨.of k k, T₀⟩ : ChartFamily H C) (forget H E)} {w : TwoChartSystem H E}
  {c : BinaryCofan u.right w}

/-- A first-order deformation of a family with connection which is constant as a family of torsors
is one of the isomorphisms with the torsor. -/
theorem exists_algHom (hu : IsInitial u) (hc : IsColimit c) (x : (algebra H E).obj c.pt →ₐ[k] k) :
    ∃ h : TwoChartTorsor.Hom (x.comp ((algebra H E).map c.inr).hom) w.toChartFamily.family T₀,
      ∀ {N : Type u} [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
        {g : w.toChartFamily.base →ₐ[k] TrivSqZeroExt k N}
        {T : TwoChartTorsor H C (TrivSqZeroExt k N)}
        {F : TwoChartTorsor.Hom g w.toChartFamily.family T}
        {q : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k N) T T₀}
        {s : TwoChartTorsor.Hom (TrivSqZeroExt.inlAlgHom k k N) T₀ T}, (q.comp F).Agrees h →
          (q.comp s).Agrees (TwoChartTorsor.Hom.id T₀) →
            ∃ G : (algebra H E).obj c.pt →ₐ[k] TrivSqZeroExt k N,
              (TrivSqZeroExt.fstHom k k N).comp G = x ∧
                G.comp ((algebra H E).map c.inr).hom = g := by
  let l : u.right ⟶ c.pt := c.inl
  obtain ⟨hx, hi⟩ := (u.hom ≫ (forget H E).map l).map.exists_agrees_factor (χ := x)
    (Subsingleton.elim _ _) (TwoChartTorsor.Hom.id T₀)
  obtain ⟨D₀, hD₀⟩ := hx.exists_carries c.pt.connection
  let Z₀ : TwoChartSystem H E := ⟨⟨.of k k, T₀⟩, D₀⟩
  let v : c.pt ⟶ Z₀ := ⟨⟨CommAlgCat.ofHom x, hx⟩, hD₀⟩
  refine ⟨hx.comp c.inr.1.map, fun {N} _ _ _ _ {g T F q s} hF hs ↦ ?_⟩
  obtain ⟨D, hD⟩ := F.exists_carries w.connection
  let Z : TwoChartSystem H E := ⟨⟨.of k (TrivSqZeroExt k N), T⟩, D⟩
  let a : w ⟶ Z := ⟨⟨CommAlgCat.ofHom g, F⟩, hD⟩
  have hq : (q.comp F).maps = (hx.comp c.inr.1.map).maps :=
    Prod.ext hF.2.1 (Prod.ext hF.2.2.1 hF.2.2.2)
  let r : Z ⟶ Z₀ := ⟨⟨CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k N), q⟩,
    hD.of_comp hq (hD₀.comp c.inr.2)⟩
  let σ : StructuredArrow (⟨.of k k, T₀⟩ : ChartFamily H C) (forget H E) :=
    StructuredArrow.mk (Y := Z) ⟨CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k k N), s⟩
  let τ : StructuredArrow (⟨.of k k, T₀⟩ : ChartFamily H C) (forget H E) :=
    StructuredArrow.mk (Y := Z₀) (𝟙 _)
  let G : c.pt ⟶ Z := hc.desc (BinaryCofan.mk (hu.to σ).right a)
  have hl : l ≫ G = (hu.to σ).right := hc.fac _ ⟨.left⟩
  have hr : c.inr ≫ G = a := hc.fac _ ⟨.right⟩
  have h₁ : u.hom ≫ (forget H E).map ((hu.to σ).right ≫ r) = τ.hom := by
    rw [Functor.map_comp, ← Category.assoc, StructuredArrow.w]
    exact ChartFamily.hom_ext_of_agrees hs
  have h₂ : u.hom ≫ (forget H E).map (l ≫ v) = τ.hom := by
    rw [Functor.map_comp, ← Category.assoc]
    exact ChartFamily.hom_ext_of_agrees hi
  have hG : G ≫ r = v := BinaryCofan.IsColimit.hom_ext hc
    ((Category.assoc l G r).symm.trans ((congrArg (· ≫ r) hl).trans
      (congrArg (·.right) (hu.hom_ext (StructuredArrow.homMk (f' := τ) _ h₁)
        (StructuredArrow.homMk (f' := τ) _ h₂)))))
    ((Category.assoc c.inr G r).symm.trans ((congrArg (· ≫ r) hr).trans
      (Subtype.ext (ChartFamily.hom_ext_of_agrees hF))))
  exact ⟨G.1.base.hom, congrArg (·.1.base.hom) hG, congrArg (·.1.base.hom) hr⟩

variable [Algebra.FiniteType k H]

/-- The isomorphisms of a torsor with a family of finite type are of finite type. -/
theorem finiteType_coproduct (hu : IsInitial u) (hc : IsColimit c)
    [Algebra.FiniteType k w.toChartFamily.base] :
    Algebra.FiniteType k ((algebra H E).obj c.pt) := by
  obtain ⟨c', ⟨hc'⟩, h⟩ := exists_binaryCofan hu w
  let r : w ⟶ c'.pt := c'.inr
  let e := hc'.coconePointUniqueUpToIso hc
  have h₁ : (algebraMap k ((algebra H E).obj c'.pt)).FiniteType := by
    rw [← ((algebra H E).map r).hom.comp_algebraMap]
    exact h.comp (RingHom.finiteType_algebraMap.2
      (inferInstanceAs (Algebra.FiniteType k w.toChartFamily.base)))
  have : Algebra.FiniteType k ((algebra H E).obj c'.pt) := RingHom.finiteType_algebraMap.1 h₁
  exact .of_surjective ((algebra H E).map e.hom).hom
    (ConcreteCategory.bijective_of_isIso ((algebra H E).map e.hom)).2

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {n : ℕ}
  {d : Fin n → Fin n → H} {b : Basis (Fin n) k (PointDerivation k H)}

attribute [local instance] AffineTorsor.rowsModule in
/-- **The codimension of the connections on a torsor** in a family of local systems is at most the
dimension of the deformations of the torsor. -/
theorem finrank_cotangent_le (hu : IsInitial u) (hc : IsColimit c)
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) (hH : HopfAlgebra.IsReductive k H)
    [Algebra.FiniteType k w.toChartFamily.base] (x : (algebra H E).obj c.pt →ₐ[k] k) :
    finrank k (RingHom.ker (x.comp ((algebra H E).map c.inr).hom)).Cotangent ≤
      finrank k (RingHom.ker x).Cotangent + finrank k (T₀.P.rows (fun i l ↦ antipode k (d l i)) ⧸
        LinearMap.range (T₀.cechBase (fun i l ↦ antipode k (d l i)) 0)) := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  have := finiteType_coproduct hu hc
  have := T₀.finite_quotient_cech
    (FDComod.isComatrix_of_coact (M := HopfAlgebra.adjointComodule k H) hb).transpose_antipode 0
  obtain ⟨h, hG⟩ := exists_algHom hu hc x
  let y : w.toChartFamily.base →ₐ[k] k := x.comp ((algebra H E).map c.inr).hom
  obtain ⟨f, hf, hsurj⟩ := TrivSqZeroExt.exists_surjective y
  obtain ⟨T₁, ⟨F₁⟩⟩ := w.toChartFamily.family.exists_hom f
  obtain ⟨q₁, hq₁⟩ := F₁.exists_agrees_factor (χ := TrivSqZeroExt.fstHom k k _) hf h
  obtain ⟨t, ht⟩ := q₁.exists_class hμ hb
  obtain ⟨e, φ, hφ, h₀, hle⟩ := TensorProduct.exists_surjective_rTensor_eq_zero t
  obtain ⟨T', ⟨D⟩⟩ := T₁.exists_hom (TrivSqZeroExt.map φ)
  obtain ⟨q, hq⟩ := D.exists_agrees_factor (χ := TrivSqZeroExt.fstHom k k (Fin e → k))
    (AlgHom.ext fun z ↦ by simp) q₁
  obtain ⟨s, hs⟩ := ht D (Prod.ext hq.2.1 (Prod.ext hq.2.2.1 hq.2.2.2)) h₀
  obtain ⟨G, hG₁, hG₂⟩ := hG (F := D.comp F₁) (s := s) ((hq.comp_right F₁).trans hq₁)
    ⟨Subsingleton.elim _ _, congrArg (·.1) hs, congrArg (·.2.1) hs, congrArg (·.2.2) hs⟩
  have hmap : Function.Surjective (TrivSqZeroExt.map φ) := fun z ↦ by
    obtain ⟨m, hm⟩ := hφ z.snd
    exact ⟨.inl z.fst + .inr m, by ext <;> simp [hm]⟩
  have hGs : Function.Surjective G := fun z ↦ by
    obtain ⟨r, hr⟩ := (hmap.comp hsurj) z
    exact ⟨_, (DFunLike.congr_fun hG₂ r).trans hr⟩
  have := TrivSqZeroExt.finrank_le_finrank_cotangent hGs hG₁
  rw [finrank_fin_fun] at hle this
  refine hle.trans (Nat.add_le_add this (finrank_quotient_congr (fun t v ↦ ?_) fun v ↦ ?_).le)
  · exact Subtype.ext (funext fun j ↦ (algebraMap_smul (k ⊗[k] C.A) t (v.1 j)).symm)
  · exact exists_congr fun z ↦ by rw [← T₀.cechBase_apply]

end LanglandsSpectral.TwoChartSystem
