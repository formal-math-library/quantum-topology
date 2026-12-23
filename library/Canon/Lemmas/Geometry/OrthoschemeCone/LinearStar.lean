/-
Stars of an interval embedded in the lattice of subspaces.
-/
import Canon.Lemmas.Geometry.OrthoschemeCone.LinearDist
import Canon.Lemmas.Geometry.OrthoschemeCone.Transport

/-!
# Stars of an embedded interval

A grading-preserving order embedding into the lattice of subspaces maps cones without increasing
distances. If the elements comparable to the weighted elements of a point are closed under
intersections and sums, the star of that point embeds isometrically: the segment of an apartment
between two of its points only meets sums and intersections of their elements.

## Main definitions

* `Geometry.OrthoschemeCone.IsLinearGrading r a b φ`: such an embedding.
* `Geometry.OrthoschemeCone.IsLinearGrading.push`: the map of cones.

## Main results

* `Geometry.OrthoschemeCone.IsLinearGrading.dist_push_push`: closed stars embed isometrically.
-/

open Set Function Module

namespace Geometry.OrthoschemeCone

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {P : Type*} [PartialOrder P] {N : ℕ} {r : P → ℕ} {a b : P}

/-- An order embedding of the interval from `a` to `b` into the subspaces, with `r` the dimension
and `b` the whole space. -/
structure IsLinearGrading (r : P → ℕ) (a b : P) (φ : P → Submodule K V) : Prop where
  le_iff : ∀ z z', φ z ≤ φ z' ↔ z ≤ z'
  rank : ∀ z, finrank K (φ z) = r z
  map_bot : φ a = ⊥
  map_top : φ b = ⊤

namespace IsLinearGrading

variable {φ : P → Submodule K V} (hφ : IsLinearGrading r a b φ)
include hφ

theorem injective : Injective φ := fun _ _ h =>
  le_antisymm ((hφ.le_iff _ _).1 h.le) ((hφ.le_iff _ _).1 h.ge)

theorem lt_iff {z z' : P} : φ z < φ z' ↔ z < z' := by
  simp only [lt_iff_le_not_ge, hφ.le_iff]

omit [PartialOrder P] hφ in
theorem exists_of_extend_ne_zero {w : P → ℝ} {W : Submodule K V} (h : extend φ w 0 W ≠ 0) :
    ∃ z, φ z = W := by
  by_contra hne
  exact h (extend_apply' _ _ _ hne)

/-- The image of a point: the weights moved along the embedding. -/
noncomputable def push (p : OrthoschemeCone N r a b) :
    OrthoschemeCone N subspaceRank (⊥ : Submodule K V) ⊤ where
  weight := extend φ p.weight 0
  mem W hW := by
    obtain ⟨z, rfl⟩ := exists_of_extend_ne_zero hW
    rw [hφ.injective.extend_apply] at hW
    exact ⟨hφ.map_bot ▸ hφ.lt_iff.2 (p.mem z hW).1, le_top⟩
  chain W hW W' hW' hne := by
    rw [mem_support] at hW hW'
    obtain ⟨z, rfl⟩ := exists_of_extend_ne_zero hW
    obtain ⟨z', rfl⟩ := exists_of_extend_ne_zero hW'
    rw [hφ.injective.extend_apply] at hW hW'
    exact (p.chain hW hW' fun e => hne (congrArg φ e)).imp (hφ.le_iff _ _).2 (hφ.le_iff _ _).2
  nonneg W hW := by
    by_cases h : ∃ z, φ z = W
    · obtain ⟨z, rfl⟩ := h
      rw [hφ.injective.extend_apply]
      exact p.nonneg z fun e => hW (e ▸ hφ.map_top)
    · rw [extend_apply' _ _ _ h]
      exact le_rfl

/-- The point with the weights moved back along the embedding. -/
noncomputable def pull (o : OrthoschemeCone N subspaceRank (⊥ : Submodule K V) ⊤) :
    OrthoschemeCone N r a b where
  weight z := o.weight (φ z)
  mem _ hz := ⟨hφ.lt_iff.1 (hφ.map_bot.symm ▸ (o.mem _ hz).1),
    (hφ.le_iff _ _).1 (hφ.map_top.symm ▸ le_top)⟩
  chain _ hz _ hz' hne :=
    (o.chain hz hz' fun e => hne (hφ.injective e)).imp (hφ.le_iff _ _).1 (hφ.le_iff _ _).1
  nonneg _ hz := o.nonneg _ fun e => hz (hφ.injective (e.trans hφ.map_top.symm))

theorem weight_push (p : OrthoschemeCone N r a b) (z : P) :
    (hφ.push p).weight (φ z) = p.weight z := hφ.injective.extend_apply _ _ _

theorem pull_push (p : OrthoschemeCone N r a b) : hφ.pull (hφ.push p) = p :=
  OrthoschemeCone.ext (funext (hφ.weight_push p))

theorem support_push (p : OrthoschemeCone N r a b) :
    support (hφ.push p).weight = φ '' support p.weight := by
  ext W
  refine ⟨fun hW => ?_, fun ⟨z, hz, e⟩ => by rwa [← e, mem_support, hφ.weight_push]⟩
  obtain ⟨z, rfl⟩ := exists_of_extend_ne_zero hW
  exact ⟨z, by rwa [mem_support, ← hφ.weight_push p z], rfl⟩

theorem joined_push {p q : OrthoschemeCone N r a b} (h : Joined p q) :
    Joined (hφ.push p) (hφ.push q) := by
  rw [Joined, hφ.support_push, hφ.support_push, ← image_union]
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hne
  exact (h hz hz' fun e => hne (congrArg φ e)).imp (hφ.le_iff _ _).2 (hφ.le_iff _ _).2

theorem joined_pull {o o' : OrthoschemeCone N subspaceRank (⊥ : Submodule K V) ⊤}
    (h : Joined o o') : Joined (hφ.pull o) (hφ.pull o') := fun _ hz _ hz' hne =>
  (h hz hz' fun e => hne (hφ.injective e)).imp (hφ.le_iff _ _).1 (hφ.le_iff _ _).1

variable [Fintype P] [Fintype (Submodule K V)]

theorem vec_push (p : OrthoschemeCone N r a b) : vec (hφ.push p) = vec p := by
  classical
  have hra : r a = 0 := by rw [← hφ.rank, hφ.map_bot, finrank_bot]
  have hbot : subspaceRank (⊥ : Submodule K V) = 0 := finrank_bot K V
  ext i
  simp only [vec, hra, hbot, zero_le, if_true, tail]
  refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ)) fun W _ hW => ?_).symm.trans
    ((Finset.sum_image hφ.injective.injOn).trans (Finset.sum_congr rfl fun z _ => ?_))
  · rw [show (hφ.push p).weight W = 0 from extend_apply' _ _ _ fun ⟨z, hz⟩ =>
      hW (Finset.mem_image.2 ⟨z, Finset.mem_univ _, hz⟩), ite_self]
  · rw [hφ.weight_push, show subspaceRank (φ z) = r z from hφ.rank z]

theorem vec_pull {o : OrthoschemeCone N subspaceRank (⊥ : Submodule K V) ⊤}
    (h : support o.weight ⊆ range φ) : vec (hφ.pull o) = vec o := by
  rw [← hφ.vec_push]
  congr 1
  refine OrthoschemeCone.ext (funext fun W => ?_)
  by_cases hW : W ∈ range φ
  · obtain ⟨z, rfl⟩ := hW
    exact hφ.weight_push _ z
  · exact (extend_apply' _ _ _ hW).trans (notMem_support.1 fun h' => hW (h h')).symm

/-- The embedding does not increase distances. -/
theorem dist_push_le (p q : OrthoschemeCone N r a b) : dist (hφ.push p) (hφ.push q) ≤ dist p q :=
  dist_map_le hφ.push (fun _ _ => hφ.joined_push) (fun p q => by rw [hφ.vec_push, hφ.vec_push]) p q

/-- **Closed stars embed isometrically.** If the elements comparable to those of weight in `y`
are closed under intersections and sums, two points joined to `y` keep their distance. -/
theorem dist_push_push [FiniteDimensional K V] (hV : finrank K V = N)
    {y p q : OrthoschemeCone N r a b} (hp : Joined y p) (hq : Joined y q)
    (hclosed : ∀ u v, (∀ f ∈ support y.weight, (u ≤ f ∨ f ≤ u) ∧ (v ≤ f ∨ f ≤ v)) →
      ∃ z z', φ z = φ u ⊓ φ v ∧ φ z' = φ u ⊔ φ v) :
    dist (hφ.push p) (hφ.push q) = dist p q := by
  classical
  refine le_antisymm (hφ.dist_push_le p q) ?_
  set G : Set P := {z | ∀ f ∈ support y.weight, z ≤ f ∨ f ≤ z}
  have hG : ∀ o, Joined y o → support o.weight ⊆ G := fun o h z hz f hf => by
    rcases eq_or_ne z f with rfl | hne
    · exact .inl le_rfl
    · exact (h (.inr hz) (.inl hf) hne)
  have hbd : ∀ z, a ≤ z ∧ z ≤ b := fun z => ⟨(hφ.le_iff _ _).1 (hφ.map_bot ▸ bot_le),
    (hφ.le_iff _ _).1 (hφ.map_top ▸ le_top)⟩
  obtain ⟨β, hβ, hinter, hunion, X, -, Y, -, hX, -, -, hY, -, -⟩ :=
    exists_apartment_of_joined hV (joined_self (hφ.push p)) (joined_self (hφ.push q))
  set 𝒟 : Finset (Fin N) → Prop := fun B => β B ∈ φ '' G
  have hempty : 𝒟 ∅ := ⟨a, fun f _ => .inl (hbd f).1, by rw [hφ.map_bot, hβ.map_empty]⟩
  have huniv : 𝒟 Finset.univ := ⟨b, fun f _ => .inr (hbd f).2, by rw [hφ.map_top, hβ.map_univ]⟩
  have hop : ∀ A B, 𝒟 A → 𝒟 B → 𝒟 (A ∩ B) ∧ 𝒟 (A ∪ B) := by
    rintro A B ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    obtain ⟨z, z', hz, hz'⟩ := hclosed u v fun f hf => ⟨hu f hf, hv f hf⟩
    refine ⟨⟨z, fun f hf => ?_, by rw [hinter, hz, eu, ev]⟩,
      ⟨z', fun f hf => ?_, by rw [hunion, hz', eu, ev]⟩⟩
    · rw [← hφ.le_iff, ← hφ.le_iff f z, hz]
      rcases hu f hf with h₁ | h₁
      · exact .inl (inf_le_left.trans ((hφ.le_iff _ _).2 h₁))
      rcases hv f hf with h₂ | h₂
      · exact .inl (inf_le_right.trans ((hφ.le_iff _ _).2 h₂))
      exact .inr (le_inf ((hφ.le_iff _ _).2 h₁) ((hφ.le_iff _ _).2 h₂))
    · rw [← hφ.le_iff, ← hφ.le_iff f z', hz']
      rcases hu f hf with h₁ | h₁
      · rcases hv f hf with h₂ | h₂
        · exact .inl (sup_le ((hφ.le_iff _ _).2 h₁) ((hφ.le_iff _ _).2 h₂))
        exact .inr (((hφ.le_iff _ _).2 h₂).trans le_sup_right)
      exact .inr (((hφ.le_iff _ _).2 h₁).trans le_sup_left)
  set D : Fin N → Finset (Fin N) := fun m =>
    (Finset.univ.filter fun B => 𝒟 B ∧ m ∈ B).inf id
  have hlat : ∀ B : Finset (Fin N), (∀ m ∈ B, D m ⊆ B) → 𝒟 B := fun B hB => by
    have hD : ∀ m, 𝒟 (D m) := fun m => by
      refine Finset.inf_induction (p := 𝒟) ?_ (fun A hA B hB => (hop A B hA hB).1)
        fun B hB => (Finset.mem_filter.1 hB).2.1
      simpa using huniv
    have e : B = B.sup D := by
      refine le_antisymm (fun m hm => Finset.mem_sup.2 ⟨m, hm, ?_⟩) (Finset.sup_le hB)
      exact Finset.mem_inf.2 fun C hC => (Finset.mem_filter.1 hC).2.2
    rw [e]
    exact Finset.sup_induction hempty (fun A hA B hB => (hop A B hA hB).2) fun m _ => hD m
  have hends : ∀ {o : OrthoschemeCone N r a b} {Z}, Joined y o → hβ.point Z = hφ.push o →
      ∀ m i, i ∈ D m → Z m ≤ Z i := fun {o Z} ho hZ m i hi => by
    by_contra hlt
    have hmem : 𝒟 (superlevel Z (Z i)) := by
      rcases hβ.superlevel_mem_support Z (Z i) with h | h | h
      · exact ⟨a, fun f _ => .inl (hbd f).1, hφ.map_bot.trans h.symm⟩
      · exact ⟨b, fun f _ => .inr (hbd f).2, hφ.map_top.trans h.symm⟩
      · rw [hZ] at h
        obtain ⟨z, hz, e⟩ := (hφ.support_push o) ▸ mem_support.2 h
        exact ⟨z, hG o ho hz, e⟩
    have := Finset.mem_inf.1 hi (superlevel Z (Z i)) (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hmem, by simpa [superlevel] using hlt⟩)
    simp [superlevel] at this
  set Z : ℝ → EuclideanSpace ℝ (Fin N) := fun t => X + t • (Y - X)
  have hsupp : ∀ t ∈ Icc (0 : ℝ) 1, support (hβ.point (Z t)).weight ⊆ range φ := fun t ht W hW => by
    rcases hβ.eq_top_or_exists_superlevel hW with rfl | ⟨s, rfl⟩
    · exact ⟨b, hφ.map_top⟩
    obtain ⟨z, -, e⟩ := hlat (superlevel (Z t) s) fun m hm i hi => by
      have hiff : ∀ j, j ∈ superlevel (Z t) s ↔ s < Z t j := fun j => by simp [superlevel]
      rw [hiff] at hm ⊢
      simp only [Z, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hm ⊢
      nlinarith [mul_le_mul_of_nonneg_left (hends hp hX m i hi) (sub_nonneg.2 ht.2),
        mul_le_mul_of_nonneg_left (hends hq hY m i hi) ht.1]
    exact ⟨z, e⟩
  have hp' : p = hφ.pull (hβ.point (Z 0)) := by simp [Z, hX, hφ.pull_push]
  have hq' : q = hφ.pull (hβ.point (Z 1)) := by simp [Z, hY, hφ.pull_push]
  rw [← hX, ← hY, dist_point_point hV hβ hinter, hp', hq']
  have := Metric.dist_le_of_finite_closed_cover (γ := fun t => hφ.pull (hβ.point (Z t)))
    (v := ‖X - Y‖) (Finset.univ : Finset (Equiv.Perm (Fin N)))
    (fun σ => Icc 0 1 ∩ {t | Antitone fun i => Z t (σ i)})
    (fun σ _ => isClosed_Icc.inter (by
      simp only [Antitone, Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le (by fun_prop) (by fun_prop)))
    (fun σ _ u hu t ht hut => ?_) (zero_le_one' ℝ)
    fun t ht => ⟨decreasingOrder (Z t), Finset.mem_univ _, ht, antitone_decreasingOrder _⟩
  · simpa using this
  · have hj : Joined (hβ.point (Z u)) (hβ.point (Z t)) := (hβ.isChain σ).mono
      (union_subset (hβ.support_point_subset hu.2) (hβ.support_point_subset ht.2))
    rw [dist_eq_of_joined (hφ.joined_pull hj), hφ.vec_pull (hsupp u hu.1),
      hφ.vec_pull (hsupp t ht.1), ← dist_eq_of_joined hj, dist_point_point hV hβ hinter,
      show Z u - Z t = (t - u) • (X - Y) by simp only [Z]; module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hut), mul_comm]

end IsLinearGrading

end Geometry.OrthoschemeCone
