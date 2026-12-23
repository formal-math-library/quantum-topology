/-
The numbering of the double points of a singular link and the order of the two preimages of each
are a marking of its curves: what the markings of given curves are, and that unfoldings do not
depend on them.
-/
import Canon.Lemmas.Knot.SingularLink

/-!
# The marking of a singular link

Besides its curves, a `Knot.MarkedSingularLink` carries a numbering of its double points and, for
each double point, its two preimages on the circles, in an order and as real parameters.  This file
shows that these data are a marking of the curves that can be chosen freely and has no effect on
unfoldings.

## Main results

* `Knot.MarkedSingularLink.exists_perm_sameParam_branch`: two singular links with the same curves
  have the same preimages of double points, up to a permutation of the double points, an exchange of
  the two preimages of some of them, and whole numbers of turns around the circles.
* `Knot.MarkedSingularLink.exists_branch_eq`: conversely, every such change of the preimages of a
  singular link is the marking of a singular link with the same curves.
* `Knot.MarkedSingularLink.exists_toFun_eq_and_branch_eq_iff`: the two together, a description of
  all the markings of the curves of a singular link.
* `Knot.MarkedSingularLink.IsUnfolding.of_sameParam_branch`,
  `Knot.MarkedSingularLink.exists_perm_isUnfolding_iff`: two singular links with the same curves
  have the same unfoldings, up to a permutation of the coordinates of `ℝ ^ k`.
* `Vassiliev.Cube.sum_comp_perm`: the alternating sum over the vertices of a cube does not change
  when the coordinates are permuted.
-/

open scoped Manifold ContDiff

namespace Vassiliev.Cube

variable {ι : Type*} [Fintype ι] {A : Type*} [AddCommGroup A]

/-- Permuting the coordinates of a vertex of a cube does not change the number of its `false`
coordinates. -/
theorem numFalse_comp_perm (σ : Equiv.Perm ι) (η : ι → Bool) :
    numFalse (fun i => η (σ i)) = numFalse η := by
  unfold numFalse
  refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_) (fun _ _ _ _ h => σ.injective h)
    fun i hi => ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
  · simpa using hi
  · simpa using hi

/-- The alternating sum of a function over the vertices of a cube does not change when the
coordinates of the cube are permuted. -/
theorem sum_comp_perm [DecidableEq ι] (σ : Equiv.Perm ι) (f : (ι → Bool) → A) :
    ∑ η : ι → Bool, (-1 : ℤ) ^ numFalse η • f (fun i => η (σ i)) =
      ∑ η : ι → Bool, (-1 : ℤ) ^ numFalse η • f η := by
  refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl Bool)) _ _ fun η => ?_
  have h : (σ.symm.arrowCongr (Equiv.refl Bool)) η = fun i => η (σ i) := rfl
  rw [h, numFalse_comp_perm]

end Vassiliev.Cube

namespace Knot

namespace MarkedSingularLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n k : ℕ}

/-! ### The markings of given curves -/

/-- Two singular links with the same curves have the same double points with the same preimages:
there are a permutation `σ` of the double points and a choice `s` of double points whose two
preimages are exchanged such that the preimage `b` of the `j`-th double point of the one is
the same point of the circles as the preimage `b` or `!b`, according to `s j`, of the `σ j`-th
double point of the other. -/
theorem exists_perm_sameParam_branch (K K' : MarkedSingularLink I M n k)
    (h : ∀ i t, K' i t = K i t) :
    ∃ (σ : Equiv.Perm (Fin k)) (s : Fin k → Bool),
      ∀ j b, SameParam (K'.branch j b) (K.branch (σ j) (xor b (s j))) := by
  have key : ∀ j, ∃ l c, SameParam (K'.branch j true) (K.branch l c) ∧
      SameParam (K'.branch j false) (K.branch l !c) := by
    intro j
    have e := K'.apply_branch j
    rw [h, h] at e
    exact K.exists_branch_of_eq e (K'.not_sameParam_branch j)
  choose f c hf1 hf2 using key
  have hinj : Function.Injective f := by
    intro j j' hj
    have b1 := hf1 j'
    have b2 := hf2 j'
    rw [← hj] at b1 b2
    by_cases hc : c j' = c j
    · rw [hc] at b1
      exact (K'.branch_injective _ _ _ _ ((hf1 j).trans b1.symm)).1
    · have hc' : (!c j') = c j := by
        cases h1 : c j' <;> cases h2 : c j <;> simp_all
      rw [hc'] at b2
      exact (K'.branch_injective _ _ _ _ ((hf1 j).trans b2.symm)).1
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun j => !c j,
    fun j b => ?_⟩
  cases b
  · simpa using hf2 j
  · simpa using hf1 j

/-- The marking of a singular link can be changed freely: renumbering the double points by a
permutation `σ`, exchanging the two preimages of the double points `j` with `s j` true, and
replacing each preimage by any parameter of the same point of its circle, gives the preimages of
the double points of a singular link with the same curves. -/
theorem exists_branch_eq (K : MarkedSingularLink I M n k) {br : Fin k → Bool → Fin n × ℝ}
    {σ : Equiv.Perm (Fin k)} {s : Fin k → Bool}
    (hbr : ∀ j b, SameParam (br j b) (K.branch (σ j) (xor b (s j)))) :
    ∃ K' : MarkedSingularLink I M n k, K'.toFun = K.toFun ∧ K'.branch = br := by
  have hnot : ∀ j b, SameParam (br j !b) (K.branch (σ j) !(xor b (s j))) := by
    intro j b
    have h := hbr j (!b)
    rwa [Bool.not_xor] at h
  refine ⟨MarkedSingularLink.mk
            (isManifold := K.isManifold)
            (t2Space := K.t2Space)
            (toFun := K.toFun)
            (branch := br)
            (contMDiff := K.contMDiff)
            (mfderiv_ne_zero := K.mfderiv_ne_zero)
            (isInteriorPoint := K.isInteriorPoint)
            (eq_iff := fun p q => ?_)
            (branch_injective := fun j b j' b' h => ?_)
            (transversal := fun j => ?_), rfl, rfl⟩
  · rw [K.eq_iff]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨l, b, h1, h2⟩
      have e1 := hbr (σ.symm l) (xor b (s (σ.symm l)))
      have e2 := hnot (σ.symm l) (xor b (s (σ.symm l)))
      rw [Equiv.apply_symm_apply, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at e1 e2
      exact ⟨σ.symm l, xor b (s (σ.symm l)), h1.trans e1.symm, h2.trans e2.symm⟩
    · rintro ⟨j, b, h1, h2⟩
      exact ⟨σ j, xor b (s j), h1.trans (hbr j b), h2.trans (hnot j b)⟩
  · obtain ⟨h1, h2⟩ := K.branch_injective _ _ _ _ (((hbr j b).symm.trans h).trans (hbr j' b'))
    have h3 := σ.injective h1
    subst h3
    exact ⟨rfl, by simpa using h2⟩
  · have h := K.transversal (σ j)
    rw [K.velocity_eq_of_sameParam (hbr j true), K.velocity_eq_of_sameParam (hbr j false)]
    cases hs : s j
    · simpa [hs] using h
    · simp only [Bool.xor_true, Bool.not_true, Bool.not_false]
      exact LinearIndependent.pair_symm_iff.1 h

/-- **The markings of a singular link.**  Let `K` be a singular link with `k` double points.  A
family `br` of `2k` parameter points is the family of the preimages of the double points of a
singular link with the curves of `K` exactly when it arises from the preimages of the double
points of `K` by a permutation of the double points, an exchange of the two preimages of some of
them, and whole numbers of turns around the circles. -/
theorem exists_toFun_eq_and_branch_eq_iff (K : MarkedSingularLink I M n k)
    (br : Fin k → Bool → Fin n × ℝ) :
    (∃ K' : MarkedSingularLink I M n k, K'.toFun = K.toFun ∧ K'.branch = br) ↔
      ∃ (σ : Equiv.Perm (Fin k)) (s : Fin k → Bool),
        ∀ j b, SameParam (br j b) (K.branch (σ j) (xor b (s j))) := by
  constructor
  · rintro ⟨K', h1, rfl⟩
    exact K.exists_perm_sameParam_branch K' fun i t => by rw [h1]
  · rintro ⟨σ, s, h⟩
    exact K.exists_branch_eq h

/-! ### Unfoldings do not depend on the marking -/

variable {K K' : MarkedSingularLink I M n k} {F : (Fin k → ℝ) → Fin n → ℝ → M}

/-- Parameter points that are the same point of the circles carry the same velocity on every
member of an unfolding. -/
theorem IsUnfolding.velocity_eq_of_sameParam (hF : K.IsUnfolding F) (u : Fin k → ℝ)
    {p q : Fin n × ℝ} (h : SameParam p q) :
    velocity I (F u p.1) p.2 = velocity I (F u q.1) q.2 := by
  obtain ⟨i, s⟩ := p
  obtain ⟨i', t⟩ := q
  obtain ⟨h1, m, hm⟩ := h
  simp only at h1 hm
  subst h1
  have hs : s = t + m * (2 * Real.pi) := by linarith
  rw [hs]
  exact velocity_add_of_periodic ((hF.periodic u i).int_mul m) t
    (((hF.contMDiff u i).mdifferentiable (by simp)) _)

/-- Parameter points that are the same point of the circles have the same image under every
member of an unfolding. -/
theorem IsUnfolding.apply_eq_of_sameParam (hF : K.IsUnfolding F) (u : Fin k → ℝ)
    {p q : Fin n × ℝ} (h : SameParam p q) : F u p.1 p.2 = F u q.1 q.2 :=
  (hF.eq_iff u p q).2 (Or.inl h)

/-- Three vectors stay linearly independent when the first two are exchanged and the third is
replaced by its opposite. -/
theorem linearIndependent_swap_neg_sub {V : Type*} [AddCommGroup V] [Module ℝ V] {a b c d : V}
    (h : LinearIndependent ℝ ![a, b, c - d]) : LinearIndependent ℝ ![b, a, d - c] := by
  have h1 : LinearIndependent ℝ (![a, b, c - d] ∘ ![1, 0, 2]) :=
    h.comp ![1, 0, 2] (by decide)
  have h2 : ![a, b, c - d] ∘ ![1, 0, 2] = ![b, a, c - d] := by
    funext i
    fin_cases i <;> rfl
  rw [h2] at h1
  have h3 := linearIndependent_neg_third h1
  rwa [neg_sub] at h3

/-- An unfolding of a singular link `K` unfolds every singular link `K'` with the same curves,
once its coordinates are renumbered as the double points of `K'` are: if the preimages of the
`j`-th double point of `K'` are those of the `σ j`-th double point of `K`, in the same order or
exchanged and up to whole numbers of turns, then `w ↦ F (w ∘ σ⁻¹)` unfolds `K'`. -/
theorem IsUnfolding.of_sameParam_branch (hF : K.IsUnfolding F) (h : ∀ i t, K' i t = K i t)
    {σ : Equiv.Perm (Fin k)} {s : Fin k → Bool}
    (hbr : ∀ j b, SameParam (K'.branch j b) (K.branch (σ j) (xor b (s j)))) :
    K'.IsUnfolding fun w => F fun l => w (σ.symm l) := by
  have hnot : ∀ j b, SameParam (K'.branch j !b) (K.branch (σ j) !(xor b (s j))) := by
    intro j b
    have h := hbr j (!b)
    rwa [Bool.not_xor] at h
  refine ⟨fun i => ?_, fun i t => ?_, fun w i t => hF.mfderiv_ne_zero _ i t, fun w p q => ?_,
    fun w j hj => ?_⟩
  · have h0 : ContDiff ℝ ∞ fun w : Fin k → ℝ => fun l => w (σ.symm l) :=
      contDiff_pi.2 fun l => contDiff_apply ℝ ℝ (σ.symm l)
    have h1 : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) ∞
        fun x : (Fin k → ℝ) × ℝ => ((fun l => x.1 (σ.symm l) : Fin k → ℝ), x.2) :=
      (h0.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact (hF.contMDiff_uncurry i).comp h1
  · rw [h]
    exact hF.apply_zero i t
  · rw [hF.eq_iff]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨l, b, hl, h1, h2⟩
      have e1 := hbr (σ.symm l) (xor b (s (σ.symm l)))
      have e2 := hnot (σ.symm l) (xor b (s (σ.symm l)))
      rw [Equiv.apply_symm_apply, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at e1 e2
      exact ⟨σ.symm l, xor b (s (σ.symm l)), hl, h1.trans e1.symm, h2.trans e2.symm⟩
    · rintro ⟨j, b, hj, h1, h2⟩
      exact ⟨σ j, xor b (s j), by simpa using hj, h1.trans (hbr j b), h2.trans (hnot j b)⟩
  · have hu : (fun l => w (σ.symm l)) (σ j) = 0 := by simpa using hj
    have hupd : ∀ x : ℝ, (fun l => Function.update w j x (σ.symm l)) =
        Function.update (fun l => w (σ.symm l)) (σ j) x := by
      intro x
      funext l
      by_cases hl : l = σ j
      · subst hl
        simp
      · have hl' : σ.symm l ≠ j := fun e => hl (by rw [← e, Equiv.apply_symm_apply])
        simp [Function.update_of_ne hl, Function.update_of_ne hl']
    have hpt : ∀ b, (fun x => F (fun l => Function.update w j x (σ.symm l)) (K'.branch j b).1
          (K'.branch j b).2) =
        fun x => F (Function.update (fun l => w (σ.symm l)) (σ j) x)
          (K.branch (σ j) (xor b (s j))).1 (K.branch (σ j) (xor b (s j))).2 := by
      intro b
      funext x
      rw [hupd x]
      exact hF.apply_eq_of_sameParam _ (hbr j b)
    have hL := hF.linearIndependent (fun l => w (σ.symm l)) (σ j) hu
    rw [hF.velocity_eq_of_sameParam _ (hbr j true), hF.velocity_eq_of_sameParam _ (hbr j false),
      hpt true, hpt false]
    cases hs : s j
    · simpa [hs] using hL
    · simp only [Bool.xor_true, Bool.not_true, Bool.not_false]
      exact linearIndependent_swap_neg_sub hL

/-- **Unfoldings do not depend on the marking.**  Two singular links with the same curves have
the same unfoldings, up to the numbering of the coordinates of `ℝ ^ k`: there is a permutation
`σ` of the double points such that a family `F` unfolds the one exactly when `w ↦ F (w ∘ σ⁻¹)`
unfolds the other. -/
theorem exists_perm_isUnfolding_iff (K K' : MarkedSingularLink I M n k)
    (h : ∀ i t, K' i t = K i t) :
    ∃ σ : Equiv.Perm (Fin k), ∀ F : (Fin k → ℝ) → Fin n → ℝ → M,
      K.IsUnfolding F ↔ K'.IsUnfolding fun w => F fun l => w (σ.symm l) := by
  obtain ⟨σ, s, hbr⟩ := K.exists_perm_sameParam_branch K' h
  refine ⟨σ, fun F => ⟨fun hF => hF.of_sameParam_branch h hbr, fun hF => ?_⟩⟩
  have hbr' : ∀ j b, SameParam (K.branch j b)
      (K'.branch (σ.symm j) (xor b (s (σ.symm j)))) := by
    intro j b
    have e := hbr (σ.symm j) (xor b (s (σ.symm j)))
    rw [Equiv.apply_symm_apply, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at e
    exact e.symm
  have h2 := hF.of_sameParam_branch (fun i t => (h i t).symm) hbr'
  have h3 : (fun w : Fin k → ℝ => F fun l => (fun l' => w (σ.symm.symm l')) (σ.symm l)) = F := by
    funext w
    congr 1
    funext l
    simp
  rwa [h3] at h2

end MarkedSingularLink

end Knot
