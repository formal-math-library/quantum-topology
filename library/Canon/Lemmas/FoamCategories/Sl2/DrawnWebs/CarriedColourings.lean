/-
Homeomorphisms of the plane carry the colourings of webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.SeenColourings
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.WordWebs
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.BrickCells
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.CarriedStrands
import Canon.Lemmas.FoamCategories.Sl2.PathsBetween

/-!
# Colourings under homeomorphisms

In a colouring of a web the difference of the heights of the two pigments changes exactly at the
edges labelled `1`. So a homeomorphism that carries these edges of one web onto those of another one
carries the colourings.

* `FoamCat.Sl2.AllWebs.thinPart`: the points of the edges labelled `1`.
* `FoamCat.Sl2.AllWebs.exists_colours_of_image`: **the colouring that is carried.**
-/

open Set Filter Topology GlFoam.Brick PresentedBicategory

namespace FoamCat.Sl2.AllWebs

variable {W W' : ℤ × ℤ → ℤ} {b : Fin 2 → ℤ × ℤ → ℤ} {p q : ℤ × ℤ} {z w : ℝ × ℝ}

/-- The points of the edges labelled `1`: bricks meet there whose heights differ by an odd
number. -/
def thinPart (W : ℤ × ℤ → ℤ) : Set (ℝ × ℝ) :=
  {z | ∃ p q, z ∈ brickCell p ∧ z ∈ brickCell q ∧ Odd (W p - W q)}

/-- Nothing is drawn inside a brick. -/
theorem notMem_thinPart (h : z ∈ interior (brickCell p)) : z ∉ thinPart W := by
  rintro ⟨q, r, hq, hr, ho⟩
  rw [← eq_of_mem_interior h hq, ← eq_of_mem_interior h hr, sub_self] at ho
  exact absurd ho (by decide)

/-- The difference of the heights of the two pigments at a point. -/
noncomputable def gapAt (b : Fin 2 → ℤ × ℤ → ℤ) (z : ℝ × ℝ) : ℤ :=
  b 0 (brickAt z) - b 1 (brickAt z)

/-- The difference changes by at most one between neighbours. -/
theorem Colours.natAbs_sub_le (hb : Colours W b) (h : IsNearBrick p q) :
    (b 0 p - b 1 p - (b 0 q - b 1 q)).natAbs ≤ 1 := by
  have h₀ := hb.2 0 p q h
  have h₁ := hb.2 1 p q h
  unfold Follows at h₀ h₁
  rcases Int.sign_trichotomy (W p - W q) with h | h | h <;> omega

/-- Off the edges labelled `1` the difference does not change. -/
theorem Colours.gapAt_eq (hb : Colours W b) (hz : z ∉ thinPart W) (hp : z ∈ brickCell p) :
    gapAt b z = b 0 p - b 1 p := by
  have h := hb.natAbs_sub_le (isNearBrick_of_mem (mem_brickCell_brickAt z) hp)
  have ho : ¬Odd (W (brickAt z) - W p) := fun ho => hz ⟨_, _, mem_brickCell_brickAt z, hp, ho⟩
  rw [← hb.1, ← hb.1, Fin.sum_univ_two, Fin.sum_univ_two, Int.odd_iff] at ho
  unfold gapAt
  omega

/-- **A homeomorphism carries colourings**, if it carries the edges labelled `1` of the web `W` onto
those of `W'`, and fixes all points far above and below, where the two webs agree. -/
theorem exists_colours_of_image (hb : Colours W b) (hW' : IsPlaneWeb W') {φ : (ℝ × ℝ) ≃ₜ ℝ × ℝ}
    {R : ℝ} (hφ : ∀ z, R ≤ |z.2| → φ z = z)
    (hR : ∀ p : ℤ × ℤ, R ≤ |(p.1 + 2 * p.2 : ℝ)| → W' p = W p)
    (h : φ '' thinPart W = thinPart W') :
    ∃ b', Colours W' b' ∧ (∀ p : ℤ × ℤ, R ≤ |(p.1 + 2 * p.2 : ℝ)| → ∀ x, b' x p = b x p) ∧
      ∀ p, b 0 p - b 1 p = gapAt b' (φ (brickMiddle p p)) := by
  have hmem : ∀ {z}, φ.symm z ∈ thinPart W ↔ z ∈ thinPart W' := fun {z} => by
    rw [← h, ← φ.injective.mem_set_image, φ.apply_symm_apply]
  -- the difference that is carried
  obtain ⟨D, hD⟩ : ∃ D : ℤ × ℤ → ℤ, ∀ p, D p = gapAt b (φ.symm (brickMiddle p p)) :=
    ⟨_, fun _ => rfl⟩
  have key : ∀ {z p}, z ∉ thinPart W' → z ∈ brickCell p → gapAt b (φ.symm z) = D p := by
    intro z p hz hp
    rw [hD]
    have hoff : ∀ w ∈ segment ℝ (brickMiddle p p) z, w ∉ thinPart W' := fun w hw => by
      rw [← insert_endpoints_openSegment] at hw
      rcases hw with rfl | rfl | hw
      · exact notMem_thinPart (brickMiddle_mem_interior p)
      · exact hz
      · exact notMem_thinPart ((convex_brickCell p).openSegment_interior_self_subset_interior
          (brickMiddle_mem_interior p) hp hw)
    refine (convex_segment (𝕜 := ℝ) _ _).isPreconnected.eq_of_eventually_eq
      (f := fun w => gapAt b (φ.symm w)) (fun w hw => mem_nhdsWithin_of_mem_nhds ?_)
      (right_mem_segment ..) (left_mem_segment ..)
    filter_upwards [φ.symm.continuous.continuousAt.eventually
      (eventually_mem_brickCell (φ.symm w))] with v hv
    exact (hb.gapAt_eq (fun hv => hoff w hw (hmem.1 hv)) hv).symm
  have hjump : ∀ {p q}, IsNearBrick p q →
      (D p - D q).natAbs ≤ 1 ∧ (D p - D q - (W' p - W' q)) % 2 = 0 := by
    intro p q hpq
    have hm := fun r => brickMiddle_mem_iff (r := r) hpq
    rcases Int.emod_two_eq_zero_or_one (W' p - W' q) with ho | ho
    · have hoff : brickMiddle p q ∉ thinPart W' := by
        rintro ⟨r, s, hr, hs, hrs⟩
        rw [Int.odd_iff] at hrs
        rcases (hm r).1 hr with rfl | rfl <;> rcases (hm s).1 hs with rfl | rfl <;> omega
      have := key hoff ((hm p).2 (.inl rfl))
      have := key hoff ((hm q).2 (.inr rfl))
      omega
    -- both differences at the edge of the first web are among those at the edge of the second
    obtain ⟨p₀, q₀, hp₀, hq₀, ho₀⟩ :=
      hmem.2 ⟨p, q, (hm p).2 (.inl rfl), (hm q).2 (.inr rfl), Int.odd_iff.2 ho⟩
    have hval : ∀ {r}, φ.symm (brickMiddle p q) ∈ brickCell r →
        b 0 r - b 1 r = D p ∨ b 0 r - b 1 r = D q := by
      intro r hr
      have hcl : φ.symm (brickMiddle p q) ∈ closure (interior (brickCell r)) := by
        rw [(convex_brickCell r).closure_interior_eq_closure_of_nonempty_interior
          ⟨_, brickMiddle_mem_interior r⟩]
        exact subset_closure hr
      have hev : ∀ᶠ w in 𝓝 (φ.symm (brickMiddle p q)),
          brickMiddle p q ∈ brickCell (brickAt (φ w)) := by
        have := φ.continuous.tendsto (φ.symm (brickMiddle p q))
        rw [φ.apply_symm_apply] at this
        exact this.eventually (eventually_mem_brickCell _)
      obtain ⟨w, hw, hwr⟩ := (mem_closure_iff_frequently.1 hcl).and_eventually hev |>.exists
      have e := key (z := φ w) (fun hv => notMem_thinPart hw (by
        rwa [← hmem, φ.symm_apply_apply] at hv)) (mem_brickCell_brickAt _)
      rw [φ.symm_apply_apply, hb.gapAt_eq (notMem_thinPart hw) (interior_subset hw)] at e
      rcases (hm _).1 hwr with h' | h' <;> rw [h'] at e
      exacts [.inl e, .inr e]
    have h₁ := hval hp₀
    have h₂ := hval hq₀
    have h₃ := hb.natAbs_sub_le (isNearBrick_of_mem hp₀ hq₀)
    rw [← hb.1, ← hb.1, Fin.sum_univ_two, Fin.sum_univ_two, Int.odd_iff] at ho₀
    omega
  -- far above and below nothing is changed
  have hfar : ∀ p : ℤ × ℤ, R ≤ |(p.1 + 2 * p.2 : ℝ)| → D p = b 0 p - b 1 p := fun p hp => by
    have : R ≤ |(brickMiddle p p).2| := by
      rwa [brickMiddle, add_self_div_two]
    rw [hD, φ.symm_apply_eq.2 (hφ _ this).symm, hb.gapAt_eq
      (notMem_thinPart (brickMiddle_mem_interior p)) (interior_subset (brickMiddle_mem_interior p))]
  have hpar : ∀ p, (W' p - D p) % 2 = 0 := by
    rintro ⟨i, j⟩
    have hstep : ∀ n : ℕ, (W' (i, j + n) - D (i, j + n) - (W' (i, j) - D (i, j))) % 2 = 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := (hjump (p := (i, j + n)) (q := (i, j + (n + 1 : ℕ))) (by simp [IsNearBrick])).2
        omega
    obtain ⟨n, hn⟩ := exists_nat_ge (R - i - 2 * j)
    have hp : R ≤ |(i + 2 * (j + n : ℤ) : ℝ)| := by
      refine le_trans ?_ (le_abs_self _)
      push_cast
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    have h₁ := hstep n
    have h₂ := hfar (i, j + n) hp
    have h₃ := hR (i, j + n) hp
    rw [← hb.1, Fin.sum_univ_two] at h₃
    omega
  have hb' : Colours W' ![fun p => (W' p + D p) / 2, fun p => (W' p - D p) / 2] := by
    refine ⟨fun p => ?_, fun x p q hpq => ?_⟩
    · have := hpar p
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    · obtain ⟨h₁, h₂⟩ := hjump hpq
      have h₃ := hW'.natAbs_sub_le hpq
      have h₄ := hpar p
      have h₅ := hpar q
      unfold Follows
      rcases lt_trichotomy (W' p - W' q) 0 with hs | hs | hs
      · rw [Int.sign_eq_neg_one_of_neg hs]
        fin_cases x <;> simp <;> omega
      · rw [hs, Int.sign_zero]
        fin_cases x <;> simp <;> omega
      · rw [Int.sign_eq_one_of_pos hs]
        fin_cases x <;> simp <;> omega
  refine ⟨_, hb', fun p hp x => ?_, fun p => ?_⟩
  · have h₁ := hfar p hp
    have h₂ := hR p hp
    rw [← hb.1, Fin.sum_univ_two] at h₂
    fin_cases x <;> simp <;> omega
  · have hoff : φ (brickMiddle p p) ∉ thinPart W' := fun hv =>
      notMem_thinPart (brickMiddle_mem_interior p) (by
        rwa [← hmem, φ.symm_apply_apply] at hv)
    have h₁ := key hoff (mem_brickCell_brickAt _)
    rw [φ.symm_apply_apply, hb.gapAt_eq (notMem_thinPart (brickMiddle_mem_interior p))
      (interior_subset (brickMiddle_mem_interior p))] at h₁
    have h₂ := hpar (brickAt (φ (brickMiddle p p)))
    simp only [gapAt, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-! ### Words of rows -/

variable {m : ℕ} {ℓ ℓ' : Labels m} {h : Level} {u v : List Row}

/-- A colouring of a word of rows goes on straight above and below. -/
theorem Colours.apply_clamp (hb : Colours (height h u) b) (x : Fin 2) (i j : ℤ) :
    b x (i, max 0 (min j u.length)) = b x (i, j) := by
  have key : ∀ {j k : ℤ}, j ≤ k → (k ≤ 0 ∨ u.length ≤ j) → b x (i, j) = b x (i, k) := by
    intro j k hjk h₀
    induction k, hjk using Int.leInduction with
    | base => rfl
    | succ k hk ih =>
      refine (ih (by omega)).trans (hb.apply_eq ?_ x)
      rcases h₀ with h₀ | h₀
      · rw [height_of_nonpos _ _ _ h₀, height_of_nonpos _ _ _ (by omega)]
      · rw [height_of_length_le _ _ (by omega), height_of_length_le _ _ (by omega)]
  rcases le_total j 0 with h₁ | h₁
  · rw [max_eq_left (by omega)]
    exact (key h₁ (.inl le_rfl)).symm
  rcases le_total (u.length : ℤ) j with h₂ | h₂
  · rw [max_eq_right (by omega), min_eq_right h₂]
    exact key h₂ (.inr le_rfl)
  · rw [max_eq_right (by omega), min_eq_left h₂]

/-- **A homeomorphism carries the colourings of words of rows** with given ends. -/
theorem exists_between_of_image
    (hu : wordAct Row.act u (some (labelLevel ℓ)) = some (labelLevel ℓ'))
    (hv : wordAct Row.act v (some (labelLevel ℓ)) = some (labelLevel ℓ')) {φ : (ℝ × ℝ) ≃ₜ ℝ × ℝ}
    {R : ℝ} (hφ : ∀ z, R ≤ |z.2| → φ z = z)
    (h : φ '' thinPart (height (labelLevel ℓ) u) = thinPart (height (labelLevel ℓ) v)) {L M : Pair}
    (hM : fits (some (labelLevel ℓ)) M) :
    ∃ F : Between rowStep u L M → Between rowStep v L M, Function.Injective F := by
  obtain ⟨-, r, hr⟩ := isWeb_height hu
  obtain ⟨hV, r', hr'⟩ := isWeb_height hv
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℕ, r ≤ N ∧ r' ≤ N := ⟨max r r', le_max_left _ _, le_max_right _ _⟩
  have hR : ∀ p : ℤ × ℤ, max R (3 * N + 1) ≤ |(p.1 + 2 * p.2 : ℝ)| →
      height (labelLevel ℓ) v p = height (labelLevel ℓ) u p := fun p hp => by
    have hp : (3 * N + 1 : ℤ) ≤ |p.1 + 2 * p.2| := by exact_mod_cast (le_max_right _ _).trans hp
    have hp' : p ∉ box N := fun h => by
      rw [mem_box] at h
      rw [Int.abs_eq_natAbs] at hp
      omega
    rw [(hr N hN).1 p hp', (hr' N hN').1 p hp']
  have key : ∀ s : Between rowStep u L M, ∃ b b', Colours (height (labelLevel ℓ) u) b ∧
      s.1 = pairs b 0 (u.length + 1) ∧ Colours (height (labelLevel ℓ) v) b' ∧
        (∀ p, b 0 p - b 1 p = gapAt b' (φ (brickMiddle p p))) ∧
          (IsChain rowStep v (pairs b' 0 (v.length + 1)) ∧
            (pairs b' 0 (v.length + 1)).head? = some L ∧
              (pairs b' 0 (v.length + 1)).getLast? = some M) := by
    intro s
    have hs : IsPath fits rowStep (some (labelLevel ℓ)) u s.1 := ⟨s.2.1, M, s.2.2.2, hM⟩
    obtain ⟨b, hb, hbs⟩ := exists_colours (hasRows_height (labelLevel ℓ) u)
      (fun i j hj => by rw [height_of_nonpos _ _ _ hj, height_of_nonpos _ _ _ le_rfl])
      (fun i j hj => by
        rw [height_of_length_le _ _ (by omega), height_of_length_le _ _ (by omega)])
      (by simpa only [zero_add, height_of_length_le _ _ le_rfl] using hs)
    obtain ⟨b', hb', hfar, hd⟩ := exists_colours_of_image hb hV.isPlaneWeb
      (fun z hz => hφ z ((le_max_left _ _).trans hz)) hR h
    -- the ends
    have hends : ∀ x i, b' x (i, 0) = b x (i, 0) ∧ b' x (i, v.length) = b x (i, u.length) := by
      intro x i
      obtain ⟨n, hn⟩ := exists_nat_ge (max R (3 * N + 1) + |(i : ℝ)|)
      have hn₀ : (0 : ℝ) ≤ n := n.cast_nonneg
      have hi := neg_abs_le (i : ℝ)
      have hi' := le_abs_self (i : ℝ)
      have h₁ := hfar (i, -n) (by
        refine le_trans ?_ (neg_le_abs _)
        push_cast
        linarith) x
      have h₂ := hfar (i, u.length + v.length + n) (by
        refine le_trans ?_ (le_abs_self _)
        push_cast
        have : (0 : ℝ) ≤ u.length := u.length.cast_nonneg
        have : (0 : ℝ) ≤ v.length := v.length.cast_nonneg
        linarith) x
      rw [← hb.apply_clamp, ← hb'.apply_clamp] at h₁ h₂
      rw [max_eq_left (by omega), max_eq_left (by omega)] at h₁
      rw [max_eq_right (by omega), max_eq_right (by omega), min_eq_right (by omega),
        min_eq_right (by omega)] at h₂
      exact ⟨h₁, h₂⟩
    have hL := s.2.2.1
    have hlast := s.2.2.2
    rw [hbs, pairs_add, zero_add, pairs, pairs, List.getLast?_concat, Option.some.injEq] at hlast
    rw [hbs, pairs, List.head?_cons, Option.some.injEq] at hL
    refine ⟨b, b', hb, hbs, hb', hd, ?_, ?_, ?_⟩
    · refine (hb'.isPath (a := 0) (hasRows_height _ v) ?_).1
      obtain ⟨n, hn⟩ := hM.2.2
      refine ⟨n, fun i hi x => ?_⟩
      rw [zero_add, (hends x i).2, ← hn i hi x, ← hlast]
    · rw [pairs, List.head?_cons, ← hL]
      exact congrArg some (funext fun x => funext fun i => (hends x i).1)
    · rw [pairs_add, zero_add, pairs, pairs, List.getLast?_concat, ← hlast]
      exact congrArg some (funext fun x => funext fun i => (hends x i).2)
  choose b b' hb hs hb' hd hF using key
  refine ⟨fun s => ⟨_, hF s⟩, fun s t hst => Subtype.ext ?_⟩
  have e : b' s = b' t := funext fun x => funext fun ⟨i, j⟩ => by
    rw [← (hb' s).apply_clamp, ← (hb' t).apply_clamp]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, max 0 (min j v.length) = k :=
      ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
    have := eq_of_pairs_eq_pairs (congrArg Subtype.val hst) (k := k) (by omega) x i
    rwa [zero_add, ← hk] at this
  have e' : b s = b t := funext fun x => funext fun p => by
    have h₁ := (hb s).1 p
    have h₂ := (hb t).1 p
    have h₃ := hd s p
    rw [e, ← hd t p] at h₃
    rw [← h₂, Fin.sum_univ_two, Fin.sum_univ_two] at h₁
    fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  rw [hs s, hs t, e']

end FoamCat.Sl2.AllWebs
