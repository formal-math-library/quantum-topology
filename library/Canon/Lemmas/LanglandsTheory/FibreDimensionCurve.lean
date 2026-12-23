import Canon.Lemmas.AlgebraicGeometry.OpenDenseDimension
import Canon.Lemmas.LanglandsTheory.FibreDimensionPoints
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Fibres of an irreducible closed set over a curve

Let an irreducible closed set `Z` of a scheme of finite type over an algebraically closed field
dominate a curve.  If over a non-empty open of the curve the fibres at closed points of an open
part of `Z` have dimension at most `r`, then `Z` has dimension at most `r + 1`, and all its
fibres, over every point of the curve, have dimension at most `r`.

## Main results

* `LanglandsTheory.topologicalKrullDim_le_add_one`: the dimension of `Z`.
* `LanglandsTheory.topologicalKrullDim_inter_preimage_le`: the dimension of the fibres.
* `LanglandsTheory.topologicalKrullDim_inter_preimage_le_of_isClosed`: fibres at closed points
  bound all fibres.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

noncomputable section

namespace LanglandsTheory

/-- An irreducible closed set that is not in one closed fibre has fibres of dimension less than
its own. -/
theorem topologicalKrullDim_inter_preimage_le_of_le_add_one {X Y : Scheme.{u}} (f : X ⟶ Y)
    [JacobsonSpace X] [JacobsonSpace Y] [LocallyOfFiniteType f] {Z : Set X} (hZ : IsClosed Z)
    (hZi : IsIrreducible Z) (hfib : ∀ y, IsClosed {y} → ¬ Z ⊆ f ⁻¹' {y}) {r : ℕ}
    (hr : topologicalKrullDim ↥Z ≤ (r + 1 : ℕ)) (y : Y) :
    topologicalKrullDim ↥(Z ∩ f ⁻¹' {y}) ≤ r := by
  refine iSup_le fun p => ?_
  let e : ↥(Z ∩ f ⁻¹' {y}) → ↥Z := Set.inclusion Set.inter_subset_left
  have he : IsInducing e := (IsEmbedding.inclusion Set.inter_subset_left).isInducing
  let q : LTSeries (IrreducibleCloseds ↥Z) := p.map (IrreducibleCloseds.map e he.continuous)
    (IrreducibleCloseds.map_strictMono_of_isInducing he)
  suffices h : ∃ q' : LTSeries (IrreducibleCloseds ↥Z), q'.length = p.length + 1 by
    obtain ⟨q', hq'⟩ := h
    have h1 : ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ (r + 1 : ℕ) := by
      rw [← hq']
      exact (Order.LTSeries.length_le_krullDim q').trans hr
    exact Nat.cast_le.2 (Nat.le_of_succ_le_succ (Nat.cast_le.1 h1))
  by_cases hy : IsClosed {y}
  · let T : IrreducibleCloseds ↥Z :=
      ⟨Set.univ, (Subtype.irreducibleSpace hZi).isIrreducible_univ, isClosed_univ⟩
    refine ⟨q.snoc T (show q.last < T from
      lt_of_le_of_ne (fun _ _ => trivial) fun h => hfib y hy fun z hz => ?_), rfl⟩
    have hsub : (q.last : Set ↥Z) ⊆ Subtype.val ⁻¹' (f ⁻¹' {y}) := by
      refine closure_minimal ?_ ((hy.preimage f.continuous).preimage continuous_subtype_val)
      rintro _ ⟨w, -, rfl⟩
      exact w.2.2
    exact hsub ((congrArg SetLike.coe h).ge (Set.mem_univ (⟨z, hz⟩ : ↥Z)))
  · obtain ⟨s, hs⟩ := p.head.isIrreducible.nonempty
    have hes : e s ∈ (q.head : Set ↥Z) := subset_closure ⟨s, hs, rfl⟩
    obtain ⟨x, ⟨x', hx', rfl⟩, hxc⟩ := nonempty_inter_closedPoints
      ((Set.nonempty_of_mem hes).image Subtype.val)
      (hZ.isClosedEmbedding_subtypeVal.isClosedMap _ q.head.isClosed).isLocallyClosed
    let T : IrreducibleCloseds ↥Z :=
      ⟨{x'}, isIrreducible_singleton,
        preimage_closedPoints_subset Subtype.val_injective continuous_subtype_val hxc⟩
    refine ⟨q.cons T (show T < q.head from
      lt_of_le_of_ne (Set.singleton_subset_iff.2 hx') fun h => hy ?_), by simp [q]⟩
    have hsx : e s = x' := (congrArg SetLike.coe h).ge hes
    have hfx : f x'.1 = y := hsx ▸ s.2.2
    exact hfx ▸ f.closePoints_subset_preimage_closedPoints hxc

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
  [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] [IsIntegral Y.left] (f : X ⟶ Y)
  {Z V : Set X.left} (hZ : IsClosed Z) (hZi : IsIrreducible Z) (hV : IsOpen V)
  (hne : (Z ∩ V).Nonempty) (hdom : genericPoint Y.left ∈ f.left '' Z)
  (hY : topologicalKrullDim Y.left ≤ 1) {U₀ : Set Y.left} (hU₀ : IsOpen U₀)
  (hU₀ne : U₀.Nonempty) {r : ℕ}
  (hr : ∀ y ∈ U₀, IsClosed {y} → topologicalKrullDim ↥(Z ∩ V ∩ f.left ⁻¹' {y}) ≤ r)

include hZ hZi hV hne hdom hY hU₀ hU₀ne hr

/-- **The dimension of a family over a curve**: the fibres at closed points of an open part
bound it. -/
theorem topologicalKrullDim_le_add_one : topologicalKrullDim ↥Z ≤ (r + 1 : ℕ) := by
  obtain ⟨ζ, hζ⟩ := QuasiSober.sober hZi hZ
  have hfζ : f.left ζ = genericPoint Y.left := by
    obtain ⟨z, hz, hfz⟩ := hdom
    have h1 : f.left ζ ⤳ genericPoint Y.left :=
      hfz ▸ (hζ.specializes hz).map f.left.continuous
    exact (h1.antisymm ((genericPoint_spec Y.left).specializes trivial)).eq
  have hηU : genericPoint Y.left ∈ U₀ :=
    ((genericPoint_spec Y.left).mem_open_set_iff hU₀).2 (by simpa using hU₀ne)
  obtain ⟨Y₀, hY₀, hηY₀, hY₀U⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨U₀, hU₀⟩)
    (x := genericPoint Y.left) hηU
  obtain ⟨W, hW, hζW, hWV⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨V ∩ f.left ⁻¹' Y₀, hV.inter (Y₀.2.preimage f.left.continuous)⟩) (x := ζ)
    ⟨(hζ.mem_open_set_iff hV).2 hne, show f.left ζ ∈ Y₀ from hfζ.symm ▸ hηY₀⟩
  have hWY : W ≤ f.left ⁻¹ᵁ Y₀ := fun x hx => (hWV hx).2
  refine (topologicalKrullDim_le_inter_of_isOpen X.hom hZ hZi W.2
    ⟨ζ, hζ.mem, hζW⟩).trans ?_
  -- the rings
  let A := Γ(Y.left, Y₀)
  let C := Γ(X.left, W)
  let φ := (f.left.appLE Y₀ W hWY).hom
  let ψ : k →+* A := (Y.hom.appLE ⊤ Y₀ le_top).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have : Nonempty Y₀ := ⟨⟨_, hηY₀⟩⟩
  let : Algebra k A := ψ.toAlgebra
  let : Algebra A C := φ.toAlgebra
  let : Algebra k C := (φ.comp ψ).toAlgebra
  have : IsScalarTower k A C := .of_algebraMap_eq' rfl
  have hφ : φ.FiniteType := by
    have : LocallyOfFiniteType f.left := by
      have : LocallyOfFiniteType (f.left ≫ Y.hom) := by rw [Over.w f]; infer_instance
      exact locallyOfFiniteType_of_comp f.left Y.hom
    exact f.left.finiteType_appLE hY₀ hW hWY
  have hψ : ψ.FiniteType :=
    RingHom.FiniteType.comp (Y.hom.finiteType_appLE (isAffineOpen_top _) hY₀ le_top)
      (RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  have : Algebra.FiniteType k A := hψ
  have : Algebra.FiniteType A C := hφ
  -- the part of `Z` in `W`
  let q : PrimeSpectrum C := hW.primeIdealOf ⟨ζ, hζW⟩
  have hq : hW.fromSpec q = ζ := hW.fromSpec_primeIdealOf ⟨ζ, hζW⟩
  have hcomm := IsAffineOpen.SpecMap_appLE_fromSpec f.left hY₀ hW hWY
  have hf : ∀ p : PrimeSpectrum C,
      f.left (hW.fromSpec p) = hY₀.fromSpec (PrimeSpectrum.comap φ p) :=
    fun p => congr($hcomm.symm p)
  have hq0 : PrimeSpectrum.comap φ q = ⟨⊥, Ideal.isPrime_bot⟩ := by
    refine hY₀.fromSpec.isOpenEmbedding.injective ((hf q).symm.trans ?_)
    rw [hq, hfζ]
    exact ((congrArg (fun z => hY₀.fromSpec z) (genericPoint_eq_bot_of_affine A).symm).trans
      (genericPoint_eq_of_isOpenImmersion _)).symm
  have hmem : ∀ p : PrimeSpectrum C, q.asIdeal ≤ p.asIdeal ↔ hW.fromSpec p ∈ Z := fun p => by
    rw [← hζ.def, ← specializes_iff_mem_closure, ← hq]
    exact (PrimeSpectrum.le_iff_specializes q p).trans
      hW.fromSpec.isOpenEmbedding.isInducing.specializes_iff.symm
  let B := C ⧸ q.asIdeal
  have : FaithfulSMul A B := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2
      fun a ha => ?_)
    have ha' : a ∈ (PrimeSpectrum.comap φ q).asIdeal :=
      (Ideal.Quotient.eq_zero_iff_mem (I := q.asIdeal) (a := φ a)).1 ha
    rw [hq0] at ha'
    exact ha'
  have : Algebra.FiniteType A B := .of_surjective (Ideal.Quotient.mkₐ A q.asIdeal)
    Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType k B :=
    (inferInstance : Algebra.FiniteType k A).trans (inferInstance : Algebra.FiniteType A B)
  -- the transcendence degrees
  obtain ⟨g, hg, d, hd, hfibre⟩ := exists_forall_ringKrullDim_fibre_eq (A := A) (B := B) k
  obtain ⟨s, hs⟩ := Unicity.exists_algHom_apply_ne_zero (k := k) hg
  let y₀ : PrimeSpectrum A := ⟨RingHom.ker s, RingHom.ker_isPrime s⟩
  have hy₀ : IsClosed {hY₀.fromSpec y₀} := by
    have hc : IsClosed {y₀} := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y₀).2
      (RingHom.ker_isMaximal_of_surjective s fun c => ⟨algebraMap k A c, s.commutes c⟩)
    have := LocallyOfFiniteType.jacobsonSpace Y.hom
    refine isClosed_singleton_of_isLocallyClosed_singleton ?_
    exact Set.image_singleton (f := hY₀.fromSpec) ▸ hc.isLocallyClosed.image
      hY₀.fromSpec.isOpenEmbedding.isInducing
      hY₀.fromSpec.isOpenEmbedding.isOpen_range.isLocallyClosed
  have hdr : (d : WithBot ℕ∞) ≤ r := by
    rw [← hfibre s hs, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    refine le_trans ?_ (hr _ (hY₀U (hY₀.range_fromSpec.le ⟨y₀, rfl⟩)) hy₀)
    let J := (RingHom.ker s).map (algebraMap A B)
    let π : C →+* B ⧸ J := (Ideal.Quotient.mk J).comp (Ideal.Quotient.mk q.asIdeal)
    have hπ : Function.Surjective π :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    refine IsInducing.topologicalKrullDim_le
      (f := fun p : PrimeSpectrum (B ⧸ J) =>
        (⟨hW.fromSpec (PrimeSpectrum.comap π p), ⟨⟨(hmem _).1 ?_, ?_⟩, ?_⟩⟩ :
          ↥(Z ∩ V ∩ f.left ⁻¹' {hY₀.fromSpec y₀}))) ?_
    · intro c hc
      change π c ∈ p.asIdeal
      have : π c = 0 := by
        change Ideal.Quotient.mk J (Ideal.Quotient.mk q.asIdeal c) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.2 hc, map_zero]
      rw [this]
      exact zero_mem _
    · exact (hWV (hW.range_fromSpec.le ⟨_, rfl⟩)).1
    · change f.left (hW.fromSpec _) = hY₀.fromSpec y₀
      rw [hf]
      congr 1
      refine PrimeSpectrum.ext (Eq.symm ?_)
      refine (RingHom.ker_isMaximal_of_surjective s fun c =>
        ⟨algebraMap k A c, s.commutes c⟩).eq_of_le (PrimeSpectrum.isPrime _).ne_top fun a ha => ?_
      change π (φ a) ∈ p.asIdeal
      have : π (φ a) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
      rw [this]
      exact zero_mem _
    · have hind := hW.fromSpec.isOpenEmbedding.isInducing.comp
        (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ π hπ).isInducing
      exact .of_comp (g := Subtype.val) (hind.continuous.subtype_mk _) continuous_subtype_val hind
  -- the dimension
  obtain ⟨a, ha, ha'⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := A)
  have hadd : Algebra.trdeg k B = (a + d : ℕ) := by
    rw [← trdeg_add_eq k A (A := B), ha, hd, Nat.cast_add]
  have hB : ringKrullDim B = (a + d : ℕ) := Algebra.FiniteType.ringKrullDim_eq_of_trdeg_eq k hadd
  have ha1 : (a : WithBot ℕ∞) ≤ (1 : ℕ) := by
    rw [← ha', ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, Nat.cast_one]
    exact hY₀.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hY
  have hZW : topologicalKrullDim ↥(Z ∩ W) ≤ ringKrullDim B := by
    rw [← PrimeSpectrum.topologicalKrullDim_zeroLocus q.asIdeal]
    let h : ↥(Z ∩ (W : Set X.left)) → PrimeSpectrum.zeroLocus (q.asIdeal : Set C) := fun x =>
      ⟨hW.primeIdealOf ⟨x.1, x.2.2⟩, (hmem _).2 (by
        rw [hW.fromSpec_primeIdealOf ⟨x.1, x.2.2⟩]; exact x.2.1)⟩
    have heq : (fun p : PrimeSpectrum.zeroLocus (q.asIdeal : Set C) => hW.fromSpec p.1) ∘ h =
        Subtype.val := funext fun x => hW.fromSpec_primeIdealOf ⟨x.1, x.2.2⟩
    have hind : IsInducing fun p : PrimeSpectrum.zeroLocus (q.asIdeal : Set C) =>
        hW.fromSpec p.1 :=
      hW.fromSpec.isOpenEmbedding.isInducing.comp IsInducing.subtypeVal
    refine IsInducing.topologicalKrullDim_le (f := h) ((hind.of_comp_iff).1 ?_)
    rw [heq]
    exact IsInducing.subtypeVal
  refine hZW.trans (hB.trans_le (Nat.cast_le.2 ?_))
  have h1 : a ≤ 1 := Nat.cast_le.1 ha1
  have h2 : d ≤ r := Nat.cast_le.1 hdr
  omega

/-- **All fibres over a curve from those of an open part at closed points of an open.** -/
theorem topologicalKrullDim_inter_preimage_le (hη : ¬ IsClosed {genericPoint Y.left})
    (y : Y.left) : topologicalKrullDim ↥(Z ∩ f.left ⁻¹' {y}) ≤ r := by
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  have := LocallyOfFiniteType.jacobsonSpace Y.hom
  have : LocallyOfFiniteType f.left := by
    have : LocallyOfFiniteType (f.left ≫ Y.hom) := by rw [Over.w f]; infer_instance
    exact locallyOfFiniteType_of_comp f.left Y.hom
  refine topologicalKrullDim_inter_preimage_le_of_le_add_one f.left hZ hZi (fun y' hy' h => ?_)
    (topologicalKrullDim_le_add_one f hZ hZi hV hne hdom hY hU₀ hU₀ne hr) y
  obtain ⟨z, hz, hfz⟩ := hdom
  exact hη ((hfz.symm.trans (h hz)) ▸ hy')

omit hne hdom hU₀ hU₀ne hr in
/-- **Fibres at closed points bound all fibres over a curve**, for an open part of an irreducible
closed set. -/
theorem topologicalKrullDim_inter_preimage_le_of_isClosed
    (hr : ∀ y, IsClosed {y} → topologicalKrullDim ↥(Z ∩ V ∩ f.left ⁻¹' {y}) ≤ r) (y : Y.left) :
    topologicalKrullDim ↥(Z ∩ V ∩ f.left ⁻¹' {y}) ≤ r := by
  by_cases hy : IsClosed {y}
  · exact hr y hy
  rcases (Z ∩ V ∩ f.left ⁻¹' {y}).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]
    exact iSup_le fun p => (p.head.isIrreducible.nonempty.some.2).elim
  -- a point that is not closed on a curve is the generic one
  have hgen : y = genericPoint Y.left := by
    by_contra hne'
    have := LocallyOfFiniteType.jacobsonSpace Y.hom
    obtain ⟨c, hc, hc'⟩ := nonempty_inter_closedPoints (Z := closure {y})
      ⟨y, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
    let T₀ : IrreducibleCloseds Y.left := ⟨{c}, isIrreducible_singleton, hc'⟩
    let T₁ : IrreducibleCloseds Y.left :=
      ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
    let T₂ : IrreducibleCloseds Y.left :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
    have h₁ : T₀ < T₁ := lt_of_le_of_ne (Set.singleton_subset_iff.2 hc) fun h => hy (by
      have : y ∈ ({c} : Set Y.left) := (congrArg SetLike.coe h).ge (subset_closure rfl)
      exact Set.mem_singleton_iff.1 this ▸ hc')
    have h₂ : T₁ < T₂ := lt_of_le_of_ne (fun _ _ => trivial) fun h => hne' (by
      exact ((isGenericPoint_def.2 (congrArg SetLike.coe h)).eq (genericPoint_spec Y.left)))
    have h3 : ((2 : ℕ) : WithBot ℕ∞) ≤ (1 : ℕ) :=
      (Order.LTSeries.length_le_krullDim ((RelSeries.singleton _ T₀).snoc T₁ h₁ |>.snoc T₂
        (show _ < T₂ from lt_of_eq_of_lt (RelSeries.last_snoc _ _ _) h₂))).trans (hY.trans Nat.cast_one.ge)
    exact absurd (Nat.cast_le.1 h3) (by norm_num)
  refine (IsInducing.topologicalKrullDim_le (IsEmbedding.inclusion fun z hz =>
    (⟨hz.1.1, hz.2⟩ : z ∈ Z ∩ f.left ⁻¹' {y})).isInducing).trans ?_
  exact topologicalKrullDim_inter_preimage_le f hZ hZi hV ⟨x, hx.1⟩
    ⟨x, hx.1.1, hx.2.trans hgen⟩ hY isOpen_univ Set.univ_nonempty (fun y' _ => hr y')
    (hgen ▸ hy) y

end LanglandsTheory

end
