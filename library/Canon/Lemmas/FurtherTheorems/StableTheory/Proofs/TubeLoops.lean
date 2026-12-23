/-
Closed curves off the cores of tubes.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.PunctureLoops
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.Complement
import Canon.Lemmas.Topology.PathAvoidBall

/-!
# Closed curves off the cores of tubes

A closed curve in a space is homotopic to one off the core of a tube about a sphere, and it is
contractible off the core of a tube with fibre of dimension at least three if it is contractible.
A map which is null on the core of a tube is homotopic to one which is constant near the core.

## Main results

* `FurtherTheorems.StableTheory.exists_homotopic_off_ball`,
  `FurtherTheorems.StableTheory.exists_homotopic_off_sphere`: curves pushed off a ball or a sphere.
* `FurtherTheorems.StableTheory.nullhomotopic_off_core`: contractions pushed off a core.
* `FurtherTheorems.StableTheory.exists_homotopic_const_near`: maps made constant near a core.
-/

open Set Function Topology Metric FundamentalGroup
open HandleCalculus.Wall (SphereModel)
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.StableTheory

variable {X Y K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]

/-- A closed curve is pushed into a set if the loop about it from a base point is. -/
theorem exists_homotopic_forall_mem_circle {A : Set X} {x : X} {γ : C(Circle, X)}
    (b : Path x (γ 1)) {q : Path x x} (hq : ∀ t, q t ∈ A)
    (hpq : (b.trans ((circleLoop γ).trans b.symm)).Homotopic q) :
    ∃ γ' : C(Circle, X), γ.Homotopic γ' ∧ ∀ θ, γ' θ ∈ A := by
  obtain ⟨ℓ, hℓ⟩ := exists_circleMap (b.trans ((circleLoop γ).trans b.symm))
  obtain ⟨ℓ', hℓ'⟩ := exists_circleMap q
  refine ⟨ℓ', (homotopic_of_conj b (circleLoop γ) hℓ fun t => rfl).symm.trans
    (homotopic_of_path_homotopic hpq hℓ hℓ'), fun θ => ?_⟩
  obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq θ
  rw [hℓ']
  exact hq t

/-- **Curves are pushed off a ball.** -/
theorem exists_homotopic_off_ball [T2Space X] [PathConnectedSpace X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : 1 < Module.rank ℝ E)
    {i : E → X} (hi : IsOpenEmbedding i) {r : ℝ} (hr : 0 ≤ r) (γ : C(Circle, X)) :
    ∃ γ' : C(Circle, X), γ.Homotopic γ' ∧ ∀ θ, γ' θ ∉ i '' closedBall 0 r := by
  obtain ⟨x, hx⟩ := (hi.isPathConnected_compl_image_closedBall hE hr).nonempty
  obtain ⟨q, hq, hpq⟩ := Path.exists_homotopic_forall_notMem_image_closedBall hE hi hr hx hx
    ((PathConnectedSpace.somePath x (γ 1)).trans
      ((circleLoop γ).trans (PathConnectedSpace.somePath x (γ 1)).symm))
  exact exists_homotopic_forall_mem_circle (A := (i '' closedBall 0 r)ᶜ) _ hq hpq

/-- **Curves are pushed off a sphere** with normal planes. -/
theorem exists_homotopic_off_sphere [T2Space X] {F : SphereModel → X} (hF : IsOpenEmbedding F)
    (γ : C(Circle, X)) : ∃ γ' : C(Circle, X), γ.Homotopic γ' ∧
      ∀ θ, γ' θ ∉ F '' {q | q.2 = 0} := by
  set A : Set X := (F '' {q | q.2 = 0})ᶜ with hAdef
  have hA : IsOpen A := by
    have h : IsCompact (F '' {q : SphereModel | q.2 = 0}) := by
      rw [show {q : SphereModel | q.2 = 0} = univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 2))) by
        ext q; simp]
      exact (isCompact_univ.prod isCompact_singleton).image hF.continuous
    exact h.isClosed.isOpen_compl
  have hmem : ∀ q, F q ∈ A ↔ q.2 ≠ 0 := fun q => not_congr (hF.injective.mem_set_image)
  have hs := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hsm : SimplyConnectedSpace SphereModel := SimplyConnectedSpace.prod
  have hAB : IsPathConnected (A ∩ range F) := by
    have h : A ∩ range F = F '' (univ ×ˢ {0}ᶜ) := by
      ext x
      constructor
      · rintro ⟨hx, q, rfl⟩
        exact ⟨q, ⟨trivial, (hmem q).1 hx⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(hmem q).2 hq.2, mem_range_self q⟩
    rw [h]
    exact (isPathConnected_univ.prod
      (isPathConnected_compl_singleton_of_one_lt_rank
        (by rw [← Module.finrank_eq_rank]; simp) _)).image hF.continuous
  obtain ⟨x, hx, b⟩ : ∃ x ∈ A, Nonempty (Path x (γ 1)) := by
    by_cases h : γ 1 ∈ A
    · exact ⟨_, h, ⟨Path.refl _⟩⟩
    · obtain ⟨⟨v, w⟩, hw, he⟩ := not_not.1 h
      refine ⟨F (v, EuclideanSpace.single 0 1), (hmem _).2 (by simp), ?_⟩
      rw [← he]
      exact ((PathConnectedSpace.joined _ _).map hF.continuous)
  obtain ⟨b⟩ := b
  obtain ⟨q, hq, hpq⟩ := exists_homotopic_forall_mem (J := Unit) (B := fun _ => range F) hA
    (fun _ => hF.isOpen_range) (Subsingleton.pairwise) (fun y => (em (y ∈ A)).imp_right fun h => by
      obtain ⟨q, -, hq⟩ := not_not.1 h
      exact ⟨(), q, hq⟩)
    (fun _ => hF.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace)
    (fun _ => hAB) hx hx (b.trans ((circleLoop γ).trans b.symm))
  exact exists_homotopic_forall_mem_circle b hq hpq

variable {E C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace C] [CompactSpace C]

/-- **Contractions are pushed off a core** of codimension at least three. -/
theorem nullhomotopic_off_core [T2Space X] [PathConnectedSpace X] [PathConnectedSpace C]
    (hE : 2 < Module.finrank ℝ E) {T : E × C → X} (hT : IsOpenEmbedding T)
    {γ : C(Circle, ↥(range fun c => T (0, c))ᶜ)}
    (hγ : ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range fun c => T (0, c))ᶜ, X)).comp
      γ).Nullhomotopic) : γ.Nullhomotopic := by
  obtain ⟨hc, x₀, h, h1⟩ := SimplyConnectedFour.exists_leftInverse_compl_core hE hT
  have := isPathConnected_iff_pathConnectedSpace.1 hc
  obtain ⟨g, hg⟩ := exists_representsLoop x₀ γ
  refine hg.eq_one_iff_nullhomotopic.1 ?_
  rw [← h1 g, (hg.map _).eq_one_iff_nullhomotopic.2 hγ, map_one]

/-- A family of maps of a space changed inside a compact subset of an open piece. -/
theorem exists_glued [T2Space X] {j : Y → X} (hj : IsOpenEmbedding j) {B : Set Y}
    (hB : IsCompact B) (f : C(X, K)) {W : Type*} [TopologicalSpace W] (φ : C(W × Y, K))
    (h : ∀ w, ∀ y ∉ B, φ (w, y) = f (j y)) :
    ∃ Φ : C(W × X, K), (∀ w y, Φ (w, j y) = φ (w, y)) ∧ ∀ w, ∀ x ∉ j '' B, Φ (w, x) = f x := by
  classical
  let Φ : W × X → K := fun p => if hp : p.2 ∈ range j then φ (p.1, hp.choose) else f p.2
  have h1 : ∀ w y, Φ (w, j y) = φ (w, y) := fun w y => by
    have hp : (w, j y).2 ∈ range j := mem_range_self y
    rw [show Φ (w, j y) = φ (w, hp.choose) from dif_pos hp, hj.injective hp.choose_spec]
  have h2 : ∀ w, ∀ x ∉ j '' B, Φ (w, x) = f x := fun w x hx => by
    by_cases hp : x ∈ range j
    · obtain ⟨y, rfl⟩ := hp
      rw [h1, h w y fun hy => hx ⟨y, hy, rfl⟩]
    · exact dif_neg hp
  refine ⟨⟨Φ, continuous_iff_continuousAt.2 fun ⟨w, x⟩ => ?_⟩, h1, h2⟩
  by_cases hx : x ∈ range j
  · obtain ⟨y, rfl⟩ := hx
    refine ((IsOpenEmbedding.id.prodMap hj).continuousAt_iff (x := (w, y))).1 ?_
    exact (φ.continuous.congr fun p => (h1 p.1 p.2).symm).continuousAt
  · have hn : ∀ᶠ p in 𝓝 (w, x), p.2 ∉ j '' B :=
      ((hB.image hj.continuous).isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        fun ⟨y, _, hy⟩ => hx ⟨y, hy⟩
    exact ((f.continuous.comp continuous_snd).continuousAt).congr
      (hn.mono fun p hp => (h2 p.1 p.2 hp).symm)

/-- **Maps are made constant near a core** if they are null on it. -/
theorem exists_homotopic_const_near [T2Space X] {T : E × C → X} (hT : IsOpenEmbedding T)
    (f : C(X, K)) {k : K} (hn : (f.comp ⟨fun c => T (0, c),
      hT.continuous.comp (Continuous.prodMk_right 0)⟩).Homotopic (.const C k)) :
    ∃ f' : C(X, K), f.Homotopic f' ∧ ∀ p, ‖p.1‖ ≤ 1 → f' (T p) = k := by
  have := FiniteDimensional.proper_real E
  have hB : IsCompact (closedBall (0 : E) 3 ×ˢ (univ : Set C)) :=
    (isCompact_closedBall 0 3).prod isCompact_univ
  have hBm : ∀ {y : E × C}, y ∉ closedBall (0 : E) 3 ×ˢ (univ : Set C) → 3 < ‖y.1‖ := fun hy =>
    not_le.1 fun h => hy ⟨mem_closedBall_zero_iff.2 h, trivial⟩
  -- first the values near the core are those on the core
  let c : E → ℝ := fun a => max 0 (min 1 (‖a‖ - 2))
  have hc : Continuous c := by fun_prop
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_glued hT hB f (W := I) ⟨fun p =>
    f (T ((1 - p.1 + p.1 * c p.2.1 : ℝ) • p.2.1, p.2.2)), f.continuous.comp (hT.continuous.comp
      (by fun_prop))⟩ fun s y hy => by
    have h : c y.1 = 1 := by
      have := hBm hy
      simp only [c]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    simp [h]
  let f₁ : C(X, K) := ⟨fun x => Φ (1, x), by fun_prop⟩
  have hf₁ : ∀ p : E × C, f₁ (T p) = f (T (c p.1 • p.1, p.2)) := fun p => by
    show Φ (1, T p) = _
    rw [hΦ]
    simp
  have h₁ : f.Homotopic f₁ := ⟨⟨Φ, fun x => by
    by_cases hx : x ∈ T '' (closedBall (0 : E) 3 ×ˢ (univ : Set C))
    · obtain ⟨p, -, rfl⟩ := hx
      show Φ (0, T p) = _
      rw [hΦ]
      simp
    · exact hΦ' _ x hx, fun x => rfl⟩⟩
  -- then the contraction is spread over a collar of the core
  obtain ⟨H⟩ := hn
  let m : E → ℝ := fun a => max 0 (min 1 (2 - ‖a‖))
  have hm : Continuous m := by fun_prop
  have hm01 : ∀ a, m a ∈ I := fun a => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let μ : E → I := fun a => ⟨m a, hm01 a⟩
  have hμ : Continuous μ := hm.subtype_mk _
  have hin : ∀ p : E × C, ‖p.1‖ ≤ 2 → f₁ (T p) = f (T (0, p.2)) := fun p hp => by
    have h : c p.1 = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [hf₁, h, zero_smul]
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_glued hT hB f₁ (W := I) ⟨fun p =>
    if ‖p.2.1‖ ≤ 2 then H (p.1 * μ p.2.1, p.2.2) else f₁ (T p.2),
    Continuous.if_le (by fun_prop) (f₁.continuous.comp (hT.continuous.comp continuous_snd))
      (by fun_prop) continuous_const fun p hp => by
        have h : μ p.2.1 = 0 := Subtype.ext (max_eq_left ((min_le_right _ _).trans (by linarith)))
        rw [h, mul_zero, H.apply_zero, hin _ hp.le]
        rfl⟩ fun s y hy => if_neg (by linarith [hBm hy])
  refine ⟨⟨fun x => Ψ (1, x), by fun_prop⟩, h₁.trans ⟨⟨Ψ, fun x => ?_, fun x => rfl⟩⟩,
    fun p hp => ?_⟩
  · by_cases hx : x ∈ T '' (closedBall (0 : E) 3 ×ˢ (univ : Set C))
    · obtain ⟨p, -, rfl⟩ := hx
      show Ψ (0, T p) = _
      rw [hΨ]
      show (if ‖p.1‖ ≤ 2 then H (0 * μ p.1, p.2) else f₁ (T p)) = _
      split_ifs with h
      · rw [zero_mul, H.apply_zero, hin p h]
        rfl
      · rfl
    · exact hΨ' _ x hx
  · have h : μ p.1 = 1 := Subtype.ext (by
      show max 0 (min 1 (2 - ‖p.1‖)) = 1
      rw [min_eq_left (by linarith), max_eq_right zero_le_one])
    show Ψ (1, T p) = k
    rw [hΨ]
    show (if ‖p.1‖ ≤ 2 then H (1 * μ p.1, p.2) else f₁ (T p)) = k
    rw [if_pos (by linarith), h, mul_one, H.apply_one]
    rfl

end FurtherTheorems.StableTheory

end
