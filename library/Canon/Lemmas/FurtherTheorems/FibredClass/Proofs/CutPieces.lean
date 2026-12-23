/-
A surface homeomorphism that permutes disjoint curves permutes bands and the pieces between them.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Assembly
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.CutBands
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.NormalForm
import Canon.Lemmas.Surface.BandCompletion

/-!
# Cutting a surface along permuted curves

Let a homeomorphism of a compact surface permute disjoint curves.  An isotopy makes it permute
annuli round the curves, level circle to level circle.  Then it permutes the closed pieces between
the annuli.  Each of them is completed by circles from an open piece, a component of the complement
of the curves and the boundary, and acts there as the given homeomorphism.

## Main definitions and results

* `FurtherTheorems.FibredClass.Piece γ`: the open pieces.
* `FurtherTheorems.FibredClass.IsCut γ κ Q j`: annuli and closed pieces.
* `FurtherTheorems.FibredClass.exists_isCut`: the isotopic homeomorphism that permutes them.
-/

open scoped Manifold ContDiff NNReal
open Set Function Topology Surface FurtherTheory.CutPieces BordismPresentation.Markings
open Homeomorph (IsotopicThrough)

noncomputable section

namespace FurtherTheorems.FibredClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {m : ℕ}

/-- The open pieces into which the curves `γ i` cut the surface. -/
abbrev Piece (γ : Fin m → ℝ → S) : Type :=
  {R : Set S // IsCutComponent (𝓡∂ 2) (range fun i => range (γ i)) R}

/-- A surface **cut** along the curves `γ i`: disjoint annuli `κ i` round the curves, the closed
pieces `Q k` between them, and a map `j` which carries each open piece into the closed one, where
only rims of the annuli and boundary circles are missing. -/
structure IsCut (γ : Fin m → ℝ → S) (κ : Fin m → unitInterval × Circle → S) (Q : Piece γ → Set S)
    (j : S → S) : Prop where
  /-- The annuli are disjoint. -/
  isCollarFamily : IsCollarFamily κ
  /-- The curves are their middle circles. -/
  image_half : ∀ i, κ i '' {q | (q.1 : ℝ) = 1 / 2} = range (γ i)
  /-- They lie in the interior. -/
  notMem_boundary : ∀ i q, κ i q ∉ (𝓡∂ 2).boundary S
  /-- The pieces are closed. -/
  isClosed : ∀ k, IsClosed (Q k)
  /-- The pieces are disjoint. -/
  disjoint : Pairwise (Disjoint on Q)
  /-- They fill the complement of the open annuli. -/
  iUnion_eq : ⋃ k, Q k = (⋃ i, κ i '' (Ioo 0 1 ×ˢ univ))ᶜ
  /-- The open pieces are carried into them. -/
  mapsTo : ∀ k : Piece γ, MapsTo j k (Q k)
  /-- Rims and boundary circles are missing there. -/
  exists_completion : ∀ k, ∃ (n : ℕ) (c : Fin n × Circle × ℝ≥0 → Q k),
    IsCircleCompletion ((mapsTo k).restrict j _ _) c ∧
      ∀ i, (∃ i' r, (r = 0 ∨ r = 1) ∧ ∀ z, (c (i, z, 0) : S) = κ i' (r, z)) ∨
        ∀ z, (c (i, z, 0) : S) ∈ (𝓡∂ 2).boundary S

/-- The height in a band of a point of the annulus. -/
private theorem abs_height (s : unitInterval) : |2 * (s : ℝ) - 1| ≤ 1 :=
  abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩

variable [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] {γ : Fin m → ℝ → S}

/-- **Cutting along permuted curves.**  A homeomorphism `p` of a compact surface that permutes the
curves of a system is isotopic to a homeomorphism `p'` that permutes annuli round the curves, with
their level circles, and the closed pieces between them, on which `p'` extends the action of `p` on
the open pieces. -/
theorem exists_isCut (o : Manifold.Orientation (𝓡∂ 2) S) (hγ : IsCurveSystem γ) (p : S ≃ₜ S)
    {r : Equiv.Perm (Fin m)} (hr : ∀ i, p '' range (γ i) = range (γ (r i))) :
    ∃ (p' : S ≃ₜ S) (κ : Fin m → unitInterval × Circle → S) (Q : Piece γ → Set S) (j : S → S)
      (τ : Fin m → unitInterval ≃ₜ unitInterval) (σ : Equiv.Perm (Piece γ)),
      Finite (Piece γ) ∧ IsotopicThrough ⊤ p p' ∧ IsCut γ κ Q j ∧
      (∀ i, τ i = .refl _ ∨ τ i = unitInterval.symmHomeomorph) ∧
      (∀ i s, p' '' (κ i '' ({s} ×ˢ univ)) = κ (r i) '' ({τ i s} ×ˢ univ)) ∧
      (∀ k, (σ k : Set S) = p '' k) ∧ (∀ k, MapsTo p' (Q k) (Q (σ k))) ∧
      ∀ k : Piece γ, ∀ x ∈ (k : Set S), p' (j x) = j (p x) := by
  obtain ⟨n, d, c, hd, hc, hcd, hbd, hcore⟩ := exists_collars_bands o
    (C := fun i => range (γ i)) (fun i => (hγ.isSmoothSimpleClosedCurve i).isSimpleClosedCurve)
    hγ.pairwise_disjoint_range fun i => by
      rintro _ ⟨t, rfl⟩
      exact hγ.isInteriorPoint i t
  -- the permutation of the cores
  have hci := hc.injective
  have hex : ∀ b : Fin m × Circle, ∃ z, p (c (b, 0)) = c ((r b.1, z), 0) := fun b => by
    have h1 : p (c (b, 0)) ∈ p '' range (γ b.1) :=
      mem_image_of_mem p ((hcore b.1).subset (mem_range_self b.2))
    rw [hr, ← hcore] at h1
    obtain ⟨z, hz⟩ := h1
    exact ⟨z, hz.symm⟩
  choose e₀ he₀ using hex
  have heb : Bijective fun b : Fin m × Circle => (r b.1, e₀ b) := by
    refine ⟨fun b b' h => ?_, fun ⟨i, z⟩ => ?_⟩
    · have h1 : p (c (b, 0)) = p (c (b', 0)) := by
        rw [he₀, he₀]
        exact congrArg (fun b => c (b, 0)) h
      exact congrArg Prod.fst (hci (p.injective h1))
    · obtain ⟨i, rfl⟩ := r.surjective i
      have h1 : c ((r i, z), 0) ∈ p '' range (γ i) := by
        rw [hr, ← hcore]
        exact mem_range_self z
      rw [← hcore] at h1
      obtain ⟨_, ⟨z', rfl⟩, h2⟩ := h1
      rw [he₀] at h2
      exact ⟨(i, z'), congrArg Prod.fst (hci h2)⟩
  obtain ⟨p', η, hpp', hη, hη1, hband, hT⟩ := Topology.exists_isotopicThrough_band hc p
    (Equiv.ofBijective _ heb) he₀
  -- the closed pieces
  set 𝒞 : Set (Set S) := range fun i => range (γ i) with h𝒞
  set V : Set S := ((𝓡∂ 2).boundary S ∪ ⋃₀ 𝒞)ᶜ with hVdef
  have hV : ∀ x, x ∈ V ↔ (∀ b, c (b, 0) ≠ x) ∧ ∀ i z, d (i, z, 0) ≠ x := fun x => by
    rw [hVdef, mem_compl_iff, mem_union, not_or, hbd, and_comm]
    refine and_congr ?_ (by push Not; rfl)
    simp only [h𝒞, sUnion_range, ← hcore, mem_iUnion, mem_range, not_exists, Prod.forall]
  have hVo : IsOpen V := isOpen_region_of_finite (finite_range _) (by
    rintro _ ⟨i, rfl⟩
    exact (hγ.isSmoothSimpleClosedCurve i).isSimpleClosedCurve)
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have : LocallyConnectedSpace V := hVo.locallyConnectedSpace
  have hTs : Surjective (changeHeight c collapseLine) := fun y => by
    by_cases hy : y ∈ range c
    · obtain ⟨⟨b, u⟩, rfl⟩ := hy
      obtain ⟨t, rfl⟩ := surjective_collapseLine u
      exact ⟨_, changeHeight_apply hci _ b t⟩
    · exact ⟨y, changeHeight_of_notMem hy⟩
  obtain ⟨hjT, hm, h, hF, h1, h2, h3⟩ := isCircleCompletion_of_bands hc hd hcd hV
    (X₀ := {x | ∀ b t, |t| < 1 → c (b, t) ≠ x}) (fun x => Iff.rfl) (surjInv_eq hTs)
  set j := surjInv hTs
  obtain ⟨f, hf, hfK, hfj, hcomp⟩ := hF.exists_pieces
  -- the permutation of the pieces
  have hp𝒞 : image p '' 𝒞 = 𝒞 := by
    rw [h𝒞, ← range_comp]
    exact (congrArg range (funext hr)).trans (r.surjective.range_comp fun i => range (γ i))
  have hps𝒞 : image p.symm '' 𝒞 = 𝒞 := by
    conv_lhs => rw [← hp𝒞]
    rw [← image_comp, show image p.symm ∘ image p = id from
      funext fun R => p.toEquiv.symm_image_image R, image_id]
  let σ : Equiv.Perm (Piece γ) :=
    { toFun := fun R => ⟨p '' R, isCutComponent_image_homeomorph p hp𝒞 R.2⟩
      invFun := fun R => ⟨p.symm '' R, isCutComponent_image_homeomorph p.symm hps𝒞 R.2⟩
      left_inv := fun R => Subtype.ext (p.toEquiv.symm_image_image R)
      right_inv := fun R => Subtype.ext (p.toEquiv.image_symm_image R) }
  let κ : Fin m → unitInterval × Circle → S := fun i q => c ((i, q.2), 2 * q.1 - 1)
  let Q : Piece γ → Set S := fun k => Subtype.val '' (f ⁻¹' {(k : Set S)})
  let τ : Fin m → unitInterval ≃ₜ unitInterval := fun i =>
    if η (i, 1) = 1 then .refl _ else unitInterval.symmHomeomorph
  have hηi : ∀ i z, η (i, z) = η (i, 1) := fun i z => by
    rcases (isPreconnected_univ (α := Circle)).eq_one_or_eq_neg_one_of_sq_eq
      (f := fun z => η (i, z)) (by fun_prop) (fun z _ => by
        rcases hη1 (i, z) with h | h <;> simp [h]) with h | h
    · exact (h (mem_univ z)).trans (h (mem_univ 1)).symm
    · exact (h (mem_univ z)).trans (h (mem_univ 1)).symm
  have hpV : ∀ x ∈ V, p x ∈ V ∧ p '' connectedComponentIn V x = connectedComponentIn V (p x) := by
    intro x hx
    obtain ⟨y, hy, h⟩ := (σ ⟨_, x, hx, rfl⟩).2
    have h1 : p x ∈ connectedComponentIn V y :=
      h.subset (mem_image_of_mem p (mem_connectedComponentIn hx))
    exact ⟨connectedComponentIn_subset _ _ h1, h.trans (connectedComponentIn_eq h1)⟩
  have hpj : ∀ x ∈ V, p' (j x) = j (p x) := fun x hx => by
    have h1 : changeHeight c collapseLine (p' (j x)) = p x := by
      rw [hT, surjInv_eq hTs]
    rw [← h1]
    exact (hjT _ (h1 ▸ (hpV x hx).1)).symm
  have hW : IsClosed {x | ∀ b t, |t| < 1 → c (b, t) ≠ x} := by
    have h4 := hc.isOpenMap _ (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const :
      IsOpen {q : (Fin m × Circle) × ℝ | |q.2| < 1})
    convert h4.isClosed_compl using 1
    ext x
    simp
  have hpW : ∀ x, (∀ b t, |t| < 1 → c (b, t) ≠ x) → ∀ b t, |t| < 1 → c (b, t) ≠ p' x := by
    intro x hx b t ht h
    obtain ⟨b, rfl⟩ := heb.surjective b
    have h1 : |η b * t| = |t| := by rcases hη1 b with h | h <;> simp [h]
    refine hx b (η b * t) (h1.trans_lt ht) (p'.injective ?_)
    rw [hband b _ (h1.trans_le ht.le), ← h, ← mul_assoc]
    rcases hη1 b with h | h <;> simp [h]
  have hpf : ∀ y : {x | ∀ b t, |t| < 1 → c (b, t) ≠ x}, f ⟨p' y, hpW y y.2⟩ = p '' f y := by
    intro y
    have h4 : Continuous fun y : {x | ∀ b t, |t| < 1 → c (b, t) ≠ x} =>
        (⟨p' y, hpW y y.2⟩ : {x | ∀ b t, |t| < 1 → c (b, t) ≠ x}) := by fun_prop
    obtain ⟨x, hx⟩ := hF.denseRange.exists_mem_open
      ((hf.comp_continuous h4).isOpen_fiber (f ⟨p' y, hpW y y.2⟩) |>.inter (hf.isOpen_fiber (f y)))
      ⟨y, rfl, rfl⟩
    obtain ⟨h5, h6⟩ : f ⟨p' (j x), hpW _ (hm x.2)⟩ = f ⟨p' y, hpW y y.2⟩ ∧
      f (hm.restrict j V _ x) = f y := hx
    rw [← h5, ← h6, hfj, (hpV x x.2).2, ← hfj ⟨p x, (hpV x x.2).1⟩]
    exact congrArg f (Subtype.ext (hpj x x.2))
  have hκo : ∀ i, κ i '' (Ioo 0 1 ×ˢ univ) = c '' {q | q.1.1 = i ∧ |q.2| < 1} := fun i => by
    ext x
    constructor
    · rintro ⟨⟨s, z⟩, ⟨⟨hs, hs'⟩, -⟩, rfl⟩
      have h4 : (0 : ℝ) < s := hs
      have h5 : (s : ℝ) < 1 := hs'
      exact ⟨_, ⟨rfl, abs_lt.2 ⟨by linarith, by linarith⟩⟩, rfl⟩
    · rintro ⟨⟨⟨_, z⟩, t⟩, ⟨rfl, ht⟩, rfl⟩
      have h4 := abs_lt.1 ht
      refine ⟨(⟨(t + 1) / 2, by linarith, by linarith⟩, z), ⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩
      · exact Subtype.coe_lt_coe.1 (show (0 : ℝ) < (t + 1) / 2 by linarith)
      · exact Subtype.coe_lt_coe.1 (show (t + 1) / 2 < (1 : ℝ) by linarith)
      · exact congrArg (fun t => c (_, t)) (by ring)
  refine ⟨p', κ, Q, j, τ, σ, ?_, hpp', ?_, fun i => ?_, fun i s => ?_, fun k => rfl, fun k => ?_,
    fun k x hx => hpj x (subset_region k.2 hx)⟩
  · have := isCompact_iff_compactSpace.1 hW.isCompact
    have := hf.range_finite.to_subtype
    have hk : ∀ k : Piece γ, (k : Set S) ∈ range f := fun ⟨_, x, hx, h⟩ =>
      ⟨_, (hfj ⟨x, hx⟩).trans h.symm⟩
    exact Finite.of_injective (fun k => (⟨k, hk k⟩ : range f)) fun k k' h =>
      Subtype.ext (congrArg (fun R : range f => (R : Set S)) h)
  · refine ⟨⟨fun i => ?_, ?_, fun i => ?_⟩, fun i => ?_, fun i q hq => ?_, fun k => ?_,
      fun k k' hk => ?_, ?_, fun k => ?_, fun k => ?_⟩
    · exact hc.continuous.comp (by fun_prop)
    · rintro ⟨i, s, z⟩ ⟨i', s', z'⟩ h
      obtain ⟨h4, h5⟩ := Prod.mk.inj (hci h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      rw [Subtype.ext (by linarith : (s : ℝ) = s')]
    · rw [hκo]
      exact hc.isOpenMap _ (((isOpen_discrete {i}).preimage continuous_fst.fst).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))
    · rw [← hcore]
      ext x
      constructor
      · rintro ⟨⟨s, z⟩, (hs : (s : ℝ) = 1 / 2), rfl⟩
        exact ⟨z, by simp [κ, hs]⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(⟨1 / 2, by norm_num, by norm_num⟩, z), rfl, by simp [κ]⟩
    · obtain ⟨i', z, h⟩ := (hbd _).1 hq
      exact disjoint_left.1 hcd (mem_range_self _) ⟨_, h⟩
    · exact hW.isClosedEmbedding_subtypeVal.isClosedMap _ (hf.isClosed_fiber _)
    · refine disjoint_left.2 ?_
      rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
      obtain rfl : y' = y := Subtype.ext h
      exact hk (Subtype.ext (hy.symm.trans hy'))
    · simp only [hκo]
      refine Subset.antisymm (iUnion_subset fun k => ?_) fun y hy => ?_
      · rintro _ ⟨y, -, rfl⟩ hy
        obtain ⟨i, ⟨b, t⟩, ⟨-, ht⟩, h⟩ := mem_iUnion.1 hy
        exact y.2 b t ht h
      · let w : {x | ∀ b t, |t| < 1 → c (b, t) ≠ x} :=
          ⟨y, fun b t ht h => hy (mem_iUnion.2 ⟨b.1, (b, t), ⟨rfl, ht⟩, h⟩)⟩
        obtain ⟨x, hx, h⟩ := hfK w
        exact mem_iUnion.2 ⟨⟨f w, x, hx, h⟩, w, rfl, rfl⟩
    · obtain ⟨_, x, hx, rfl⟩ := k
      exact (hcomp x hx).choose
    · obtain ⟨_, x, hx, rfl⟩ := k
      obtain ⟨hx', n', c', hc', hi⟩ := hcomp x hx
      refine ⟨n', c', hc', fun i => ?_⟩
      obtain ⟨(i' | i') | i', h4⟩ := hi i
      · exact .inl ⟨i', 1, .inr rfl, fun z =>
          (h4 _).trans ((h1 i' z 0).trans (by simp [κ]; ring_nf))⟩
      · exact .inl ⟨i', 0, .inl rfl, fun z => (h4 _).trans ((h2 i' z 0).trans (by simp [κ]))⟩
      · exact .inr fun z => (hbd _).2 ⟨i', z, ((h4 _).trans (h3 i' z 0)).symm⟩
  · by_cases h : η (i, 1) = 1
    · exact .inl (if_pos h)
    · exact .inr (if_neg h)
  · have h4 : ∀ z, p' (κ i (s, z)) = κ (r i) (τ i s, e₀ (i, z)) := fun z => by
      have h5 : η (i, z) * (2 * s - 1) = 2 * (τ i s : ℝ) - 1 := by
        rw [hηi]
        by_cases h : η (i, 1) = 1
        · rw [h, show τ i = .refl _ from if_pos h, one_mul]
          rfl
        · rw [(hη1 (i, 1)).resolve_left h, show τ i = unitInterval.symmHomeomorph from if_neg h]
          change -1 * (2 * (s : ℝ) - 1) = 2 * (1 - s) - 1
          ring
      exact (hband (i, z) _ (abs_height s)).trans
        (congrArg (fun t => c ((r i, e₀ (i, z)), t)) h5)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨⟨s', z⟩, ⟨hs, -⟩, rfl⟩, rfl⟩
      obtain rfl : s' = s := hs
      exact ⟨(τ i s', e₀ (i, z)), ⟨rfl, mem_univ _⟩, (h4 z).symm⟩
    · rintro _ ⟨⟨_, z⟩, ⟨rfl, -⟩, rfl⟩
      obtain ⟨⟨i', z'⟩, h5⟩ := heb.surjective (r i, z)
      obtain rfl : i' = i := r.injective (congrArg Prod.fst h5)
      obtain rfl : e₀ (i', z') = z := congrArg Prod.snd h5
      exact ⟨_, ⟨(s, z'), ⟨rfl, mem_univ _⟩, rfl⟩, h4 z'⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, (hpf y).trans (congrArg (image p) hy), rfl⟩

end FurtherTheorems.FibredClass
