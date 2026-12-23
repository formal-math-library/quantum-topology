import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Cluster
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Linked
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Marked
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.MiddleWays

/-!
# The snake in the middle

A small arc on the right of the middle point and one on its left cancel: regular pairs of the
submanifolds with these arcs are connected to those of the submanifolds beneath.

## Main result

* `SeidelSmith.sameMarked_snake_middle`
-/

open Set Filter Function Topology EmbeddedKahler SymplecticKhovanov Braid HeegaardFloer
open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith SeidelSmith.Transport
open scoped ContDiff Manifold Matrix.Norms.Frobenius

namespace SeidelSmith

variable {n : ℕ}

/-- The points with three of them close to zero are real and increase. -/
theorem exists_strictMono_insertPair_withPoint {i : Fin n} (hi : i.val + 1 = n) {η : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) 1) : ∃ t : Fin (2 * (n + 1)) → ℝ, StrictMono t ∧
      insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ) = fun k => (t k : ℂ) := by
  obtain ⟨h1, h2⟩ := hη
  refine ⟨fun k => if k.val < i.val then (k.val : ℝ) - n else if k.val = i.val then -η else
    if k.val = n then 0 else if k.val = n + 1 then η else k.val - n - 1, fun k l hkl => ?_,
    funext fun k => ?_⟩
  · rw [Fin.lt_def] at hkl
    have c : ∀ a b : ℕ, a < b → (a : ℝ) + 1 ≤ b := fun a b h => by exact_mod_cast h
    have ckl := c _ _ hkl
    have ci : (i.val : ℝ) + 1 = n := by exact_mod_cast hi
    dsimp only
    split_ifs <;> first
      | omega
      | linarith
      | (have := c k.val i.val (by omega); linarith)
      | (have := c (n + 1) l.val (by omega); push_cast at this; linarith)
      | (have := c k.val i.val (by omega); have := c (n + 1) l.val (by omega)
         push_cast at this; linarith)
  · by_cases k1 : k.val < i.val
    · rw [insertPair, dif_pos (by omega), withPoint_of_ne (by simp; omega)]
      simp [symmetricPoints, k1, (by omega : k.val < n)]
    by_cases k2 : k.val = i.val
    · rw [insertPair, dif_pos (by omega), withPoint_of_eq k2]
      simp [k2]
    by_cases k3 : k.val = n
    · simp [insertPair, k3, hi.symm]
    by_cases k4 : k.val = n + 1
    · rw [insertPair, dif_neg (by omega), dif_neg k3, dif_pos k4]
      simp only [if_neg k1, if_neg k2, if_neg k3, if_pos k4]
    · rw [insertPair, dif_neg (by omega), dif_neg k3, dif_neg k4, withPoint_of_ne (by simp; omega)]
      simp only [symmetricPoints, k1, k2, k3, k4, if_false]
      rw [if_neg (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring

/-- Regular pairs for links to a cluster of increasing points. -/
theorem isSame_of_linkedAlong_insertPair {i : Fin n} (hi : i.val + 1 = n) {η : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) 1) {L M : GradedSubmanifold (n + 1)}
    {x y : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p : Path x y} (op : IsOrdered p)
    (hx : IsConfigurationOf (fun k => (symmetricPoints (n + 1) k : ℂ)) x)
    (hy : IsConfigurationOf (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) y)
    {K₀ K₁ : Set (Slice (n + 1))} {g₀ g₁ : Slice (n + 1) → ℝ}
    (k₀ : LinkedAlong p L.carrier L.grading K₀ g₀) (k₁ : LinkedAlong p M.carrier M.grading K₁ g₁)
    {X : Type} [TopologicalSpace X] [ChartedSpace (Fin (2 * (n + 1)) → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin (2 * (n + 1)) → ℂ) ω X]
    {ι : X → Slice (n + 1)} {Ψ : Slice (n + 1) → ℝ}
    {J : EndomorphismPath 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) X} {deg : X → ℤ}
    (hr : range ι = fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)))
    (h : IsPotentialPair (n + 1) (fibreVolume (n + 1)) Ψ K₀ g₀ K₁ g₁ ι J deg)
    {Q : MarkedPair (Fin (2 * (n + 1)) → Matrix (Fin 2) (Fin 2) ℂ)}
    (hQ : L.IsRegular M (rootValue fun k => (symmetricPoints (n + 1) k : ℂ)) Q) :
    Q.IsSame (singularTuples _) ⟨2 * (n + 1), X, J, ι ⁻¹' K₀, ι ⁻¹' K₁, deg,
      fun x => rootValue (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) (ι x)⟩ 0 := by
  obtain ⟨γ, hγ, γ0, γ1, q, hq, oq⟩ : ∃ γ : ℝ → Fin (2 * (n + 1)) → ℂ, ContDiff ℝ ∞ γ ∧
      (fun k => (symmetricPoints (n + 1) k : ℂ)) = γ 0 ∧
      insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ) = γ 1 ∧
      ∃ q : Path x y, HasTrace γ q ∧ IsOrdered q := by
    obtain ⟨t, ht₁, ht₂⟩ := exists_strictMono_insertPair_withPoint hi hη
    refine ⟨fun s k => ((1 - s) * symmetricPoints (n + 1) k + s * t k : ℝ),
      contDiff_pi.2 fun k => Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞
        fun s : ℝ => (1 - s) * symmetricPoints (n + 1) k + s * t k),
      funext fun k => by simp, ?_,
      exists_isOrdered_of_strictMono (strictMono_symmetricPoints (n + 1)) ht₁ hx (ht₂ ▸ hy)⟩
    rw [ht₂]
    exact funext fun k => by simp
  have H := op.homotopic oq
  unfold GradedSubmanifold.IsRegular at hQ
  rw [γ0] at hQ
  rw [γ1] at hr ⊢
  exact IsPairOf.isSame_of_linkedAlong (v := fun p => rootValue (γ p.1) p.2) (by omega) hγ hq
    (k₀.of_homotopic H) (k₁.of_homotopic H) hr h ((hγ.comp contDiff_fst).rootValue contDiff_snd)
    (fun r hr y hy => rootValue_mem (hq ⟨r, hr⟩).1 hy) hQ

/-- Regular pairs in the fibre beneath the core. -/
theorem isSame_core_middle {i : Fin n} (hi : i.val + 1 = n) {η : ℝ} (hη : 0 < η)
    (hη' : ∀ k, withPoint i 0 k ≠ 0 → η < ‖withPoint i 0 k‖) {A B : GradedSubmanifold n}
    {A' B' : Set (Slice n)} {a' b' : Slice n → ℝ}
    (hA : AreJoined (fibreVolume n) (fun s => fibre n (withPoint i ((s - 1 : ℝ) : ℂ))) A.carrier
      A.grading A' a')
    (hB : AreJoined (fibreVolume n) (fun s => fibre n (withPoint i ((s - 1 : ℝ) : ℂ))) B.carrier
      B.grading B' b') {Z : Type} [TopologicalSpace Z] [ChartedSpace (Fin (2 * n) → ℂ) Z]
    [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ Z] [IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω Z] {j : Z → Slice n}
    {J : EndomorphismPath 𝓘(ℝ, Fin (2 * n) → ℂ) Z} {deg : Z → ℤ}
    (hr : range j = fibre n (withPoint i 0))
    (h : IsSpherePair n (fibreVolume n) A' a' B' b' j J deg)
    {P : MarkedPair (Fin (2 * (n + 1)) → Matrix (Fin 2) (Fin 2) ℂ)}
    (hP : A.IsRegular B (fun q => snakeValue ⟨i, by omega⟩
      (rootValue (fun k => (symmetricPoints n k : ℂ)) q)) P) :
    MarkedPair.IsSame (singularTuples _) ⟨2 * n, Z, J, j ⁻¹' A', j ⁻¹' B', deg,
      fun z => rootValue (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) (clusterCore i η (j z))⟩
      P 0 := by
  have hn : 1 ≤ n := by omega
  have hinj : Injective (withPoint i 0) := injective_withPoint hi (by norm_num)
  have e0 : withPoint i ((0 - 1 : ℝ) : ℂ) = fun k => (symmetricPoints n k : ℂ) := by
    have h1 : ((0 - 1 : ℝ) : ℂ) = -1 := by norm_num
    rw [h1, withPoint_neg_one hi]
  have e1 : withPoint i ((1 - 1 : ℝ) : ℂ) = withPoint i 0 := by simp
  obtain ⟨w, hw, hw'⟩ := exists_coreHomotopy hi hinj hη hη'
  have hA' := areJoined_right hA
  have hB' := areJoined_right hB
  rw [e1] at hA' hB'
  have jA := areJoined_self hA'.1 hA'.2
  have jB := areJoined_self hB'.1 hB'.2
  have hm : ∀ s, IsPairOf n (fibreVolume n) (fibre n (withPoint i 0)) A' a' B' b'
    (fun y => w (s, y)) ⟨2 * n, Z, J, j ⁻¹' A', j ⁻¹' B', deg, (fun y => w (s, y)) ∘ j⟩ :=
    fun s => .mk hr jB h
  have hj : ∀ z, j z ∈ fibre n (withPoint i 0) := fun z => hr ▸ mem_range_self z
  have s₁ := (hm 0).isSame_fibre (S := singularTuples _) hn contDiff_const
    (fun _ _ => hinj) jA jB hw (fun r hr y hy => (hw' y hy).1 r hr) (hm 1)
  have s₂ : P.IsSame (singularTuples _) ⟨2 * n, Z, J, j ⁻¹' A', j ⁻¹' B', deg,
      fun z => snakeValue ⟨i, by omega⟩ (rootValue (withPoint i ((1 - 1 : ℝ) : ℂ)) (j z))⟩ 0 := by
    unfold GradedSubmanifold.IsRegular at hP
    rw [← e0] at hP
    refine hP.isSame_fibre hn contDiff_withPoint_left
      (fun r hr => injective_withPoint hi (re_sub_one_mem hr)) hA hB
      (v := fun p => snakeValue ⟨i, by omega⟩ (rootValue (withPoint i ((p.1 - 1 : ℝ) : ℂ)) p.2))
      ((contDiff_snakeValue _).comp
        ((contDiff_withPoint_left.comp contDiff_fst).rootValue contDiff_snd))
      (fun r hr y hy => snakeValue_mem
        (rootValue_mem (injective_withPoint hi (re_sub_one_mem hr)) hy)) ?_
    exact .mk (by rw [hr, e1]) (by rw [e1]; exact jB) h
  have k₀ : (fun y => w (0, y)) ∘ j = fun z =>
      rootValue (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) (clusterCore i η (j z)) :=
    funext fun z => (hw' _ (hj z)).2.1
  have k₁ : (fun y => w (1, y)) ∘ j = fun z =>
      snakeValue ⟨i, by omega⟩ (rootValue (withPoint i ((1 - 1 : ℝ) : ℂ)) (j z)) :=
    funext fun z => (hw' _ (hj z)).2.2.trans (by rw [e1])
  rw [k₀, k₁] at s₁
  exact s₁.trans s₂.symm

/-- **The snake** in the middle. -/
theorem sameMarked_snake_middle {i : Fin n} (hi : i.val + 1 = n) {A B : GradedSubmanifold n}
    {L M : GradedSubmanifold (n + 1)} (h : IsArc n A L) (h' : IsArc i.val B M) :
    SameMarked A B L M (snakeValue ⟨i, by omega⟩) 1 := by
  intro P Q hP hQ
  have hn : 1 ≤ n := by omega
  have hinj : Injective (withPoint i 0) := injective_withPoint hi (by norm_num)
  obtain ⟨A', B₁, B', a', b₁, b', hA, hB₁, hB, ht, hB'⟩ := exists_areJoined_middle hi A B
  obtain ⟨Z, _, _, _, _, j, hj, hjr⟩ := exists_isKahlerEmbedding_fibre hn hinj
  have e1 : fibre n (withPoint i ((1 - 1 : ℝ) : ℂ)) = fibre n (withPoint i 0) := by simp
  have hA' := areJoined_right hA
  have hB'' := areJoined_right hB'
  rw [e1] at hA' hB''
  have hη' : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k, withPoint i 0 k ≠ 0 → η < ‖withPoint i 0 k‖ :=
    eventually_all.2 fun k => by
      by_cases hk : withPoint i 0 k = 0
      · exact .of_forall fun η h => (h hk).elim
      · exact ((eventually_lt_nhds (norm_pos_iff.2 hk)).filter_mono nhdsWithin_le_nhds).mono
          fun η h _ => h
  have hE : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨η, ⟨Ψ, hc⟩, ⟨x, y, p, α, g₀, g₁, hx, hy, op, k₀, k₁, hg₀, hg₁⟩, hη, hη'⟩ :=
    ((exists_isSame_cluster (S := singularTuples (2 * (n + 1))) i hi hA'.1 hA'.2
      (isSpherePower_of_areJoined hA A.isSpherePower) hB''.1 hB''.2
      (isSpherePower_of_areJoined hB' B.isSpherePower) ht hj hjr).and
        ((eventually_exists_linkedAlong_middle hi h h' hA hB₁ hB).and (hE.and hη'))).exists
  obtain ⟨t, ht₁, ht₂⟩ := exists_strictMono_insertPair_withPoint hi hη
  have hi' : Injective (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) :=
    ht₂ ▸ Complex.ofReal_injective.comp ht₁.injective
  obtain ⟨X, _, _, _, _, ι, hι, hr⟩ := exists_isKahlerEmbedding_fibre (n := n + 1) (by omega) hi'
  obtain ⟨J', deg', J, deg, hpair, hpot, hsame⟩ := hc X ι g₀ g₁ α α 1 hι hr k₀.isGrading
    k₁.isGrading (k₀.isSpherePower L.isSpherePower) (k₁.isSpherePower M.isSpherePower) hg₀ hg₁
    (by norm_num)
  have s₁ := isSame_of_linkedAlong_insertPair hi hη op hx hy k₀ k₁ hr hpot hQ
  have s₂ := hsame (rootValue (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)))
    (contDiff_const.rootValue contDiff_id) fun y hy => rootValue_mem hi' (hr ▸ hy)
  have s₃ := isSame_core_middle hi hη.1 hη' hA hB' hjr hpair hP
  exact (s₁.trans s₂).trans s₃

end SeidelSmith
