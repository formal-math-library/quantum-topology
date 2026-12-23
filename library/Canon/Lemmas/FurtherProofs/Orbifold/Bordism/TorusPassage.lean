/-
The rank of the homology of a slice through which the homology of a closed three-manifold passes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Homology
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Passage
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Plain
import Canon.Lemmas.FurtherProofs.SingularDetection.Rank
import Canon.Lemmas.FurtherProofs.SingularDetection.TorusAction

/-!
# Homology which passes through a torus

The homology of a closed three-manifold passes through a slice of an orbifold, and a three-torus
acts on it.  Then the rank of the homology of the slice is at least the dimension of a generalised
eigenspace of the point class.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.finrank_le_rank_homology`: complex cycles and the rank.
* `FurtherProofs.Orbifold.exists_finrank_le_rank_homology`: **the rank of the homology**.
-/

open Module Function Matrix Finset InstantonFloer.Admissible
open FurtherProofs.InstantonKnot (Numbers Laws degreePart)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- If the sum of two chains of different degrees is a boundary, so are both. -/
theorem FloerSlice.exists_eq_vecMul_of_add (N : FloerSlice) {p p' : ZMod 2} (hp : p ≠ p')
    {a a' b : N.Generator → ℂ} (ha : InstantonKnot.IsInDegree N.degree p a)
    (ha' : InstantonKnot.IsInDegree N.degree p' a') (h : a + a' = b ᵥ* N.complexDifferential) :
    ∃ b, a = b ᵥ* N.complexDifferential := by
  refine ⟨degreePart N.degree (p + 1) b, ?_⟩
  rw [← InstantonKnot.degreePart_vecMul N.degree_of_complexDifferential_ne_zero, ← h]
  funext s
  by_cases hs : N.degree s = p
  · rw [degreePart, if_pos hs, Pi.add_apply,
      not_not.1 (mt (ha' s) fun h => hp (hs.symm.trans h)), add_zero]
  · rw [degreePart, if_neg hs, not_not.1 (mt (ha s) hs)]

/-- The homology of a slice has at least the rank of a space of complex cycles in which only zero is
a boundary. -/
theorem FloerSlice.finrank_le_rank_homology (N : FloerSlice) {X : Submodule ℂ (N.Generator → ℂ)}
    (hX : ∀ a ∈ X, a ᵥ* N.complexDifferential = 0)
    (hX' : ∀ a ∈ X, ∀ b, a = b ᵥ* N.complexDifferential → a = 0) :
    finrank ℂ X ≤ Module.rank ℤ N.homology := by
  have h1 (a : N.Generator →₀ ℤ) : ⇑(N.boundary a) = ⇑a ᵥ* N.differential :=
    FloerSlice.coe_ofMatrix _ _
  refine SingularDetection.finrank_le_rank N.differential
    (Finsupp.coeFnAddHom.comp N.boundary.ker.subtype)
    (fun a ha => ⟨⟨Finsupp.equivFunOnFinite.symm a, DFunLike.coe_injective ((h1 _).trans ha)⟩, rfl⟩)
    (QuotientAddGroup.mk' (N.boundary.range.addSubgroupOf N.boundary.ker)) (fun z hz => ?_) hX hX'
  obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_zero_iff z).1 hz
  exact ⟨b, (congrArg _ hb.symm).trans (h1 b)⟩

section Torus

variable {A K : InstantonKnot.FloerSlice} {A' K' B : FloerSlice} {e : A'.Generator ≃ A.Generator}
  {e' : K'.Generator ≃ K.Generator}

/-- The generators of two slices. -/
def pairEquiv (e : A'.Generator ≃ A.Generator) (e' : K'.Generator ≃ K.Generator) :
    ∀ i, (Sum.elim (fun _ : Unit => A') (fun _ : Unit => K') i).Generator ≃
      (Sum.elim (fun _ : Unit => A) (fun _ : Unit => K) i).Generator :=
  Sum.rec (fun _ => e) fun _ => e'

/-- The generators of one slice. -/
def singleEquiv (e : A'.Generator ≃ A.Generator) :
    ∀ i, (Sum.elim (fun _ : Unit => A') noSlice i).Generator ≃
      (Sum.elim (fun _ : Unit => A) InstantonKnot.noSlice i).Generator :=
  Sum.rec (fun _ => e) isEmptyElim

theorem exists_finrank_eq (L : Laws) {D : Numbers}
    (ρ : ∀ A : InstantonKnot.FloerSlice, A.Retraction) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {θ : K.Space → ℂ}
    (hθ : InstantonKnot.IsOddSurface K.marked.curve θ 1) (hS : InstantonKnot.IsProduct S θ)
    {C₀ : InstantonKnot.Bordism (Sum.elim InstantonKnot.noSlice InstantonKnot.noSlice)
      (Sum.elim InstantonKnot.noSlice fun _ : Unit => K)}
    {R₀ : InstantonKnot.Bordism (Sum.elim (fun _ : Unit => A) fun _ : Unit => K)
      (Sum.elim (fun _ : Unit => A) InstantonKnot.noSlice)} [PreconnectedSpace R₀.Space]
    {X₀ : InstantonKnot.Bordism (Sum.elim InstantonKnot.noSlice fun _ : Unit => A)
      (Sum.elim InstantonKnot.noSlice fun _ : Unit => A)} {left right c c'}
    (h₀ : X₀.IsComposite C₀ R₀ left right c c') (hX₀ : (D.values ρ).IsPairing X₀)
    (he : A'.IsPlain A e) (he' : K'.IsPlain K e')
    {R : Bordism (Sum.elim (fun _ : Unit => A') fun _ : Unit => K')
      (Sum.elim (fun _ : Unit => A') noSlice)} {r r' c₁} (hc : Bordism.IsCount R r r' c₁)
    (hR : D.IsMatrix R₀ r r' fun x y => c₁ (fun i => (pairEquiv e e' i).symm (x i))
      fun k => (singleEquiv e k).symm (y k)) {u : K'.Generator → ℂ} {s t : ZMod 2}
    {f : (A'.Generator → ℂ) →ₗ[ℂ] B.Generator → ℂ} (hu : K'.IsCycle s u)
    (hu' : ∀ b, u ≠ b ᵥ* K'.complexDifferential) (hf : ∀ p α, A'.IsCycle p α →
      B.IsCycle (p + t) (f α) ∧ ∀ q φ, A'.IsCocycle q φ →
        R.IsSeen (Sum.rec (fun _ => α) fun _ => u) (Sum.rec (fun _ => φ) isEmptyElim) →
          ∀ b, f α ≠ b ᵥ* B.complexDifferential) :
    ∃ p : ℂ, (p = 2 ∨ p = -2) ∧ ∃ X : Submodule ℂ (B.Generator → ℂ),
      finrank ℂ X = finrank ℂ ↥(End.maxGenEigenspace A.orientation.muPoint p) ∧
        (∀ a ∈ X, a ᵥ* B.complexDifferential = 0) ∧
          ∀ a ∈ X, ∀ b, a = b ᵥ* B.complexDifferential → a = 0 := by
  obtain ⟨y, hy, b₀, hyb⟩ := he'.exists_chain (ρ K) hu
  have hy0 : y ≠ 0 := by
    rintro rfl
    refine hu' b₀ (hyb.trans ?_)
    rw [map_zero]
    exact zero_add _
  obtain ⟨p, hp, hpx⟩ := SingularDetection.exists_forall_eq_zero_of_value L (D.values ρ) hθ hS h₀
    hX₀ hy0
  let g : A.homology →ₗ[ℂ] A'.Generator → ℂ := LinearMap.funLeft ℂ ℂ e ∘ₗ (ρ A).chain
  have hg {q x} (hx : x ∈ A.part q) : A'.IsCycle q (g x) := he.isCycle_chain (ρ A) hx
  have hparts (x : A.homology) : ∃ x₀ ∈ A.part 0, ∃ x₁ ∈ A.part 1, x₀ + x₁ = x :=
    Submodule.mem_sup.1 ((A.isCompl_part 0).sup_eq_top.ge Submodule.mem_top)
  have key {q x} (hx : x ∈ A.part q) {b} (hb : f (g x) = b ᵥ* B.complexDifferential) {q' ξ}
      (hξ : InstantonKnot.FloerSlice.HasDualDegree ξ q') :
      (D.values ρ).value R₀ (InstantonKnot.FloerSlice.pair x y) ξ = 0 := by
    by_contra h
    have h1 : InstantonKnot.FloerSlice.HasDegree (InstantonKnot.FloerSlice.pair x y)
        (Sum.elim (fun _ => q) fun _ => s) := Sum.rec (fun _ => hx) fun _ => hy
    have he₁ : ∀ i, (Sum.elim (fun _ : Unit => A') (fun _ : Unit => K') i).IsPlain _
      (pairEquiv e e' i) := Sum.rec (fun _ => he) fun _ => he'
    have he₂ : ∀ k, (Sum.elim (fun _ : Unit => A') noSlice k).IsPlain _ (singleEquiv e k) :=
      Sum.rec (fun _ => he) isEmptyElim
    have h2 := (Bordism.isSeen_chain_iff he₁ he₂ ρ hc hR h1 hξ).2 h
    have hu₁ : (Sum.elim (fun _ : Unit => A') (fun _ : Unit => K') (.inr ())).IsCycle
      (Sum.elim (fun _ : Unit => q) (fun _ : Unit => s) (.inr ())) u := hu
    have h3 := (Bordism.isSeen_update_iff (b := b₀)
      (fun i => (he₁ i).isCycle_chain (ρ _) (h1 i))
      (fun k => (he₂ k).isCocycle_cochain (ρ _) (hξ k)) hu₁ (by exact hyb)).2 h2
    refine ((hf q (g x) (hg hx)).2 _ _ (he.isCocycle_cochain (ρ A) (hξ (.inl ())))
      ((congrArg₂ R.IsSeen (funext ?_) (funext ?_)).mp h3) b hb)
    · rintro (i | i)
      · exact update_of_ne (by simp) _ _
      · exact update_self _ _ _
    · rintro (k | k)
      · rfl
      · exact k.elim
  have key' {x} (hx : x ∈ End.maxGenEigenspace A.orientation.muPoint p) {b}
      (hb : f (g x) = b ᵥ* B.complexDifferential) : x = 0 := by
    refine hpx x hx fun q ξ hξ => ?_
    obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := hparts x
    have h2 := ((hf 0 _ (hg h₀)).1).isInDegree
    have h3 := ((hf 1 _ (hg h₁)).1).isInDegree
    rw [map_add, map_add] at hb
    obtain ⟨b₁, h4⟩ := B.exists_eq_vecMul_of_add (by simp) h2 h3 hb
    obtain ⟨b₂, h5⟩ := B.exists_eq_vecMul_of_add (by simp) h3 h2 ((add_comm _ _).trans hb)
    have h6 := ((D.values ρ).value R₀).map_update_add (InstantonKnot.FloerSlice.pair 0 y)
      (.inl ()) x₀ x₁
    have h7 := fun x => InstantonKnot.FloerSlice.update_pair_inl (0 : A.homology) x y
    refine ((congrArg (fun a => (D.values ρ).value R₀ a ξ) (h7 _)).symm.trans
      (congrArg (· ξ) h6)).trans ?_
    refine (_root_.add_apply _ _ _).trans ?_
    rw [h7, h7, key h₀ h4 hξ, key h₁ h5 hξ, add_zero]
  refine ⟨p, hp, LinearMap.range ((f ∘ₗ g).domRestrict _), LinearMap.finrank_range_of_inj
    ((injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (key' x.2 (b := 0)
      (hx.trans (zero_vecMul _).symm))), ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x₀, h₀, x₁, h₁, h2⟩ := hparts x
    change f (g x) ᵥ* _ = 0
    rw [← h2, map_add, map_add, add_vecMul, ((hf 0 _ (hg h₀)).1).vecMul_eq_zero,
      ((hf 1 _ (hg h₁)).1).vecMul_eq_zero, add_zero]
  · rintro _ ⟨x, rfl⟩ b hb
    obtain rfl : x = 0 := Subtype.ext (key' x.2 hb)
    exact map_zero _

end Torus

/-- **The rank of the homology of a slice** through which the homology of a closed three-manifold
`A` passes.  The slice `B` lies in the middle of a bordism from `H` and `A` to themselves, which has
another neck at a three-torus `K`.  One part of it goes from `A` and the torus to `A`, and is
closed.  If the neck is closed, then both parts become cylinders. -/
theorem exists_finrank_le_rank_homology (L : Laws) {D : Numbers}
    (ρ : ∀ A : InstantonKnot.FloerSlice, A.Retraction) {A K : InstantonKnot.FloerSlice}
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] {θ : K.Space → ℂ}
    (hθ : InstantonKnot.IsOddSurface K.marked.curve θ 1) (hS : InstantonKnot.IsProduct S θ)
    {C₀ : InstantonKnot.Bordism (Sum.elim InstantonKnot.noSlice InstantonKnot.noSlice)
      (Sum.elim InstantonKnot.noSlice fun _ : Unit => K)}
    {R₀ : InstantonKnot.Bordism (Sum.elim (fun _ : Unit => A) fun _ : Unit => K)
      (Sum.elim (fun _ : Unit => A) InstantonKnot.noSlice)} [PreconnectedSpace R₀.Space]
    {X₀ : InstantonKnot.Bordism (Sum.elim InstantonKnot.noSlice fun _ : Unit => A)
      (Sum.elim InstantonKnot.noSlice fun _ : Unit => A)} {left right c c'}
    (h₀ : X₀.IsComposite C₀ R₀ left right c c') (hX₀ : (D.values ρ).IsPairing X₀)
    {A' K' H B : FloerSlice} {e : A'.Generator ≃ A.Generator} {e' : K'.Generator ≃ K.Generator}
    (he : A'.IsPlain A e) (he' : K'.IsPlain K e')
    {W : Bordism (Sum.elim (Sum.elim (fun _ : Unit => H) fun _ : Unit => A') noSlice)
      (Sum.elim noSlice fun _ : Unit => B)}
    {W' : Bordism (Sum.elim noSlice fun _ : Unit => B)
      (Sum.elim (Sum.elim (fun _ : Unit => H) fun _ : Unit => A') noSlice)}
    {V₁ : Bordism (Sum.elim (Sum.elim (fun _ : Unit => H) fun _ : Unit => A') noSlice)
      (Sum.elim noSlice (Sum.elim (fun _ : Unit => H) fun _ : Unit => A'))}
    {Q Q₁ : Bordism (Sum.elim (fun _ : Unit => H) noSlice)
      (Sum.elim (fun _ : Unit => H) fun _ : Unit => K')}
    {R R₁ : Bordism (Sum.elim (fun _ : Unit => A') fun _ : Unit => K')
      (Sum.elim (fun _ : Unit => A') noSlice)}
    {V₂ : Bordism (Sum.elim (fun _ : Unit => H) fun _ : Unit => A')
      (Sum.elim (fun _ : Unit => H) fun _ : Unit => A')}
    {C : Bordism (Sum.elim noSlice fun _ : Unit => K') (Sum.elim noSlice noSlice)}
    {Z : Bordism (Sum.elim (fun _ : Unit => H) noSlice) (Sum.elim (fun _ : Unit => H) noSlice)}
    {Y : Bordism (fun _ : Unit => H) fun _ : Unit => H} [Nonempty W.Space] [Nonempty W'.Space]
    [Nonempty Q.Space] [Nonempty Q₁.Space] [Nonempty R.Space] [Nonempty C.Space]
    {l₁ l₂ l₃ r₁ r₂ r₃ e₁ e₂ e₃ e₁' e₂' e₃' j₁ j₂ j₃ j₄ U₁ U₂ U₃ U₄}
    (h₁ : V₁.IsComposite W W' l₁ r₁ e₁ e₁') (h₂ : V₂.IsComposite Q R l₂ r₂ e₂ e₂')
    (h₃ : Z.IsComposite Q₁ C l₃ r₃ e₃ e₃') (hQ : Q₁.IsIsomorphism Q j₁ U₁)
    (hV : (V₁.reindex (Equiv.sumEmpty _ _).symm (Equiv.emptySum _ _).symm).IsIsomorphism V₂ j₂ U₂)
    (hZ : (Z.reindex (Equiv.sumEmpty _ _).symm (Equiv.sumEmpty _ _).symm).IsIsomorphism Y j₃ U₃)
    (hY : Y.IsCylinder) (hR₁ : R₁.IsIsomorphism R j₄ U₄) {r r' c₁} (hc : Bordism.IsCount R₁ r r' c₁)
    (hR : D.IsMatrix R₀ r r' fun x y => c₁ (fun i => (pairEquiv e e' i).symm (x i))
      fun k => (singleEquiv e k).symm (y k)) {χ η : H.Generator → ℂ} {p q : ZMod 2}
    (hχ : H.IsCycle p χ) (hη : H.IsCocycle q η) (hH : ∑ s, χ s * η s ≠ 0) :
    ∃ p : ℂ, (p = 2 ∨ p = -2) ∧
      finrank ℂ ↥(End.maxGenEigenspace A.orientation.muPoint p) ≤ Module.rank ℤ B.homology := by
  obtain ⟨u, s, t, f, hu, hu', hf⟩ := exists_passage h₁ h₂ h₃ hQ hV hZ hY hχ hη hH
  obtain ⟨p, hp, X, hX, hX', hX₁⟩ := exists_finrank_eq L ρ hθ hS h₀ hX₀ he he' hc hR hu hu'
    fun p α hα => ⟨(hf p α hα).1, fun q φ hφ h => (hf p α hα).2 q φ hφ ((hR₁.isSeen_iff
      (p := Sum.elim (fun _ => p) fun _ => s) (q := Sum.elim (fun _ => q) isEmptyElim)
      (Sum.rec (fun _ => hα) fun _ => hu) (Sum.rec (fun _ => hφ) isEmptyElim)).1 h)⟩
  exact ⟨p, hp, hX ▸ B.finrank_le_rank_homology hX' hX₁⟩

end FurtherProofs.Orbifold
