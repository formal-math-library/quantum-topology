import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Canon.Lemmas.StableMappingClass.Assembly.Proofs.Torus
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Realisation
import Canon.Lemmas.StableMappingClass.Gluing.InducedHom

/-!
# Extension along handles and extension by the identity

The proofs extend automorphisms of a free group along a choice `T` of handles,
`StableMappingClass.Handles.stabExt T`.  In markings of the fundamental groups this is the official
homomorphism `StableMappingClass.IsExtensionHom` of mapping class groups, extension by the identity
along the gluing of a surface with two boundary circles, for every choice of the handles.

## Main results

* `Published2.Links.HandleExtension.exists_markedAction_eq_ext`: the two agree in markings.
* `Published2.Links.HandleExtension.exists_isExtensionHom_iff`: from genus two on the official
  homomorphism is exactly the one which the proofs use, under isomorphisms with the stabilisers of
  the surface words.
-/

open Set Function
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace Published2.Links.HandleExtension

open StableMappingClass StableMappingClass.Handles Surface Surface.Johnson FundamentalGroup

variable {k l g : ℕ}

/-! ### Two choices of as many handles differ by an automorphism -/

/-- The product of the commutators of the first `j` handles which `U` chooses. -/
def chosenWord (U : Fin l ↪o Fin g) : ℕ → FreeGroup (Fin g ⊕ Fin g)
  | 0 => 1
  | j + 1 => chosenWord U j * if h : j < l then comm (U ⟨j, h⟩) else 1

/-- What `T` passes over is what a complementary choice `U` chooses. -/
theorem skip_eq_chosenWord {T : Fin k ↪o Fin g} {U : Fin l ↪o Fin g}
    (hTU : range U = (range T)ᶜ) (m : ℕ) (hm : m ≤ g) :
    skip T m = chosenWord U (countBelow U m) := by
  induction m with
  | zero => simp [countBelow, chosenWord]
  | succ m ih =>
    obtain ⟨x, rfl⟩ : ∃ x : Fin g, (x : ℕ) = m := ⟨⟨m, hm⟩, rfl⟩
    by_cases h : x ∈ range U
    · obtain ⟨j, rfl⟩ := h
      rw [skip_succ_of_notMem T (hTU ▸ mem_range_self j : U j ∈ (range T)ᶜ), ih (U j).isLt.le,
        countBelow_succ_apply, countBelow_apply, chosenWord, dif_pos j.isLt]
    · rw [skip_succ_of_mem T (not_not.1 fun h' => h (hTU.symm ▸ h')), ih x.isLt.le,
        countBelow_succ_of_notMem U h]

/-- For a choice `T` of `k` of the `k + l` handles an automorphism that fixes the surface word
carries the first `k` handles to those of `T` and the other handles to the other ones. -/
theorem exists_moveHandles (T : Fin k ↪o Fin (k + l)) :
    ∃ β ∈ wordStabilizer (k + l), ∀ α : MulAut (FreeGroup (Fin k ⊕ Fin k)),
      Handles.ext T α = β * Handles.ext (Fin.castLEOrderEmb (Nat.le_add_right k l)) α * β⁻¹ := by
  classical
  set T₀ : Fin k ↪o Fin (k + l) := Fin.castLEOrderEmb (Nat.le_add_right k l)
  let U₀ : Fin l ↪o Fin (k + l) := Fin.natAddOrderEmb k
  have hcard : (Finset.univ.map T.toEmbedding)ᶜ.card = l := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  let U : Fin l ↪o Fin (k + l) := (Finset.univ.map T.toEmbedding)ᶜ.orderEmbOfFin hcard
  have hU : range U = (range T)ᶜ := by
    rw [Finset.range_orderEmbOfFin]
    ext x
    simp
  have hU₀ : range U₀ = (range T₀)ᶜ := by
    ext x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · refine iff_of_false ?_ fun h => h ⟨i, rfl⟩
      rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp [U₀] at this
      omega
    · refine iff_of_true ⟨j, rfl⟩ ?_
      rintro ⟨i, hi⟩
      have := congrArg Fin.val hi
      simp [T₀] at this
      omega
  -- the endomorphism
  let side : (Fin (k + l) → Fin (k + l) ⊕ Fin (k + l)) → (Fin k → Fin k ⊕ Fin k) → Fin (k + l) →
      FreeGroup (Fin (k + l) ⊕ Fin (k + l)) := fun s t =>
    Fin.addCases (fun i => inclGen T (t i)) fun j => FreeGroup.of (s (U j))
  let ψ : FreeGroup (Fin (k + l) ⊕ Fin (k + l)) →* FreeGroup (Fin (k + l) ⊕ Fin (k + l)) :=
    FreeGroup.lift (Sum.elim (side Sum.inl Sum.inl) (side Sum.inr Sum.inr))
  have hl : ∀ s t i, side s t (Fin.castAdd l i) = inclGen T (t i) := fun s t i => by simp [side]
  have hr : ∀ s t j, side s t (Fin.natAdd k j) = FreeGroup.of (s (U j)) := fun s t j => by
    simp [side]
  have hψ₀ : ∀ a, ψ (incl T₀ a) = incl T a := fun a => by
    suffices ψ.comp (incl T₀) = incl T from DFunLike.congr_fun this a
    refine FreeGroup.ext_hom _ _ fun y => ?_
    rw [MonoidHom.comp_apply, Tower.incl_castLE_of, incl_of]
    rcases y with i | i
    · exact (FreeGroup.lift_apply_of).trans (hl Sum.inl Sum.inl i)
    · exact (FreeGroup.lift_apply_of).trans (hl Sum.inr Sum.inr i)
  have hψA : ∀ j, ψ (genA (U₀ j)) = genA (U j) := fun j =>
    (FreeGroup.lift_apply_of).trans (hr Sum.inl Sum.inl j)
  have hψB : ∀ j, ψ (genB (U₀ j)) = genB (U j) := fun j =>
    (FreeGroup.lift_apply_of).trans (hr Sum.inr Sum.inr j)
  have hψw : ∀ j, ψ (chosenWord U₀ j) = chosenWord U j := fun j => by
    induction j with
    | zero => exact map_one ψ
    | succ j ih =>
      rw [chosenWord, map_mul, ih, chosenWord]
      congr 1
      split_ifs with h
      · rw [map_commutatorElement, hψA, hψB]
      · exact map_one ψ
  have hψr : ψ (surfaceRelator (k + l)) = surfaceRelator (k + l) := by
    rw [← prefixWord_self]
    conv_lhs => rw [prefixWord_eq T₀ _ le_rfl, skip_eq_chosenWord hU₀ _ le_rfl, map_mul, hψ₀, hψw,
      countBelow_self, countBelow_self]
    rw [prefixWord_eq T _ le_rfl, skip_eq_chosenWord hU _ le_rfl, countBelow_self, countBelow_self]
  have hsurj : Surjective ψ := by
    have hw : ∀ j, chosenWord U j ∈ ψ.range := fun j => ⟨_, hψw j⟩
    refine MonoidHom.range_eq_top.1 (top_le_iff.1 ?_)
    rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    refine forall_gen T (p := fun x => FreeGroup.of x ∈ ψ.range) (fun y => ?_) (fun x hx => ?_) x
    · have h : inclGen T y ∈ ψ.range := ⟨incl T₀ (FreeGroup.of y), by rw [hψ₀, incl_of]⟩
      have hs : skip T (T (Sum.elim id id y)) ∈ ψ.range := by
        rw [skip_eq_chosenWord hU _ (T _).isLt.le]
        exact hw _
      have := ψ.range.mul_mem (ψ.range.mul_mem (ψ.range.inv_mem hs) h) hs
      simpa [inclGen, mul_assoc] using this
    · obtain ⟨j, hj⟩ : Sum.elim id id x ∈ range U := hU.symm ▸ hx
      rcases x with i | i
      · exact ⟨genA (U₀ j), (hψA j).trans (congrArg genA hj)⟩
      · exact ⟨genB (U₀ j), (hψB j).trans (congrArg genB hj)⟩
  let β : MulAut (FreeGroup (Fin (k + l) ⊕ Fin (k + l))) :=
    MulEquiv.ofBijective ψ ⟨FreeGroup.injective_of_surjective_endomorphism hsurj, hsurj⟩
  have hβ : ∀ a, β a = ψ a := fun a => rfl
  have hinv : ∀ a, β⁻¹ (ψ a) = a := fun a => β.symm_apply_apply a
  refine ⟨β, hψr, fun α => (Handles.eq_ext T (fun y => ?_) fun x hx => ?_).symm⟩
  · rw [MulAut.mul_apply, MulAut.mul_apply, ← incl_of, ← hψ₀, hinv, ext_incl, hβ, hψ₀]
  · obtain ⟨j, hj⟩ : Sum.elim id id x ∈ range U := hU.symm ▸ hx
    have hj₀ : U₀ j ∉ range T₀ := (hU₀ ▸ mem_range_self j : U₀ j ∈ (range T₀)ᶜ)
    rcases x with i | i <;> obtain rfl : U j = i := hj
    · rw [show FreeGroup.of (Sum.inl (U j)) = ψ (genA (U₀ j)) from (hψA j).symm, MulAut.mul_apply,
        MulAut.mul_apply, hinv, ext_of_notMem T₀ α (x := Sum.inl (U₀ j)) hj₀, hβ]
    · rw [show FreeGroup.of (Sum.inr (U j)) = ψ (genB (U₀ j)) from (hψB j).symm, MulAut.mul_apply,
        MulAut.mul_apply, hinv, ext_of_notMem T₀ α (x := Sum.inr (U₀ j)) hj₀, hβ]

/-! ### The homomorphism of mapping class groups -/

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {o' : Manifold.Orientation (𝓡∂ 2) X} {e : S → X}

/-- Let `e` glue a surface of genus `l` with two boundary circles to a surface `S` of genus `k` with
one, giving `X`, and let `T` be a choice of `k` of the `k + l` handles.  There are markings of the
fundamental groups of `S` and `X` at boundary points, sending the boundary circles to the surface
words, in which the official homomorphism of mapping class groups induced by `e` is the extension
along `T` of the proofs. -/
theorem exists_markedAction_eq_ext (hS : IsOfType S k 1 0) (hX : IsOfType X (k + l) 1 0)
    (he : IsGluingOn o o' e l 2) (T : Fin k ↪o Fin (k + l)) (c : C(Circle, S)) (hci : Injective c)
    (hc : range c = (𝓡∂ 2).boundary S) (c' : C(Circle, X)) (hci' : Injective c')
    (hc' : range c' = (𝓡∂ 2).boundary X) :
    ∃ (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin k ⊕ Fin k))
      (μ' : FundamentalGroup X (c' 1) ≃* FreeGroup (Fin (k + l) ⊕ Fin (k + l))) (ε : ℤˣ),
      μ (circleClass c) = surfaceRelator k ^ (ε : ℤ) ∧
      μ' (circleClass c') = surfaceRelator (k + l) ∧
      ∀ φ, IsExtensionHom o o' e φ → ∀ x,
        markedAction (hc'.subset (mem_range_self 1)) μ' (φ x) =
          Handles.ext T (markedAction (hc.subset (mem_range_self 1)) μ x) := by
  obtain ⟨μ, μ', ε, hμ, hμ', h⟩ := exists_markedAction_extension hS hX he c hci hc c' hci' hc'
  obtain ⟨β, hβ, hT⟩ := exists_moveHandles T
  refine ⟨μ, μ'.trans β, ε, hμ, ?_, fun φ hφ x => ?_⟩
  · rw [MulEquiv.trans_apply, hμ']
    exact hβ
  · rw [hT, ← h φ hφ x]
    rfl

/-- **Extension along handles is extension by the identity.**  Let `e` glue a surface of genus `l`
with two boundary circles to a surface `S` of genus `k ≥ 2` with one, giving `X`.  For every choice
`T` of `k` of the `k + l` handles the mapping class groups of `S` and `X` are isomorphic to the
stabilisers of the surface words in such a way that a homomorphism is the official one induced by
`e` if and only if it is the extension along `T` of the proofs. -/
theorem exists_isExtensionHom_iff (hS : IsOfType S k 1 0) (hk : 2 ≤ k)
    (hX : IsOfType X (k + l) 1 0) (he : IsGluingOn o o' e l 2) (T : Fin k ↪o Fin (k + l)) :
    ∃ (E : Mod o (∅ : Set S) ≃* wordStabilizer k)
      (E' : Mod o' (∅ : Set X) ≃* wordStabilizer (k + l)),
      ∀ φ : Mod o (∅ : Set S) →* Mod o' (∅ : Set X),
        IsExtensionHom o o' e φ ↔ ∀ x, E' (φ x) = Handles.stabExt T (E x) := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hX.t2Space
  obtain ⟨c, hci, hc⟩ := Assembly.exists_boundaryCircle_of_isOfType o hS
  obtain ⟨c', hci', hc'⟩ := Assembly.exists_boundaryCircle_of_isOfType o' hX
  obtain ⟨μ, μ', ε, hμ, hμ', h⟩ := exists_markedAction_eq_ext hS hX he T c hci hc c' hci' hc'
  obtain ⟨E, hE⟩ := Assembly.exists_wordEquiv hS hk _ μ
    (range_markedAction (o := o) hS (by omega) _ μ c rfl hci hc hμ)
  obtain ⟨E', hE'⟩ := Assembly.exists_wordEquiv hX (by omega) _ μ'
    (range_markedAction (o := o') hX (by omega) _ μ' c' rfl hci' hc' (ε := 1)
      (hμ'.trans (zpow_one _).symm))
  have key : ∀ φ, IsExtensionHom o o' e φ → ∀ x, E' (φ x) = Handles.stabExt T (E x) :=
    fun φ hφ x => Subtype.ext ((hE' _).trans ((h φ hφ x).trans
      (congrArg (Handles.ext T) (hE x).symm)))
  refine ⟨E, E', fun φ => ⟨key φ, fun hφ => ?_⟩⟩
  obtain ⟨ψ, hψ, -⟩ := he.existsUnique_isExtensionHom
  rwa [show φ = ψ from MonoidHom.ext fun x => E'.injective ((hφ x).trans (key ψ hψ x).symm)]

end Published2.Links.HandleExtension
