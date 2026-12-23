/-
The grid complex modulo the variables of some columns, with the filtration forgotten.
-/
import Canon.Lemmas.FloerAnalysis.LINK.MonomialPieces
import Canon.Lemmas.Grid.Concordance.Switch
import Canon.Lemmas.Grid.Concordance.TopClass
import Canon.Lemmas.HeegaardFloer.TorusNormalisation.OperatorCount

/-!
# The grid complex modulo variables

With the filtration forgotten the homology of the grid complex of a grid diagram is `F₂[U]`, every
variable acting as `U`, and the variables of any two columns are homotopic.  So the homology modulo
the variables of `k + 1` distinct columns has dimension `k.choose j` in the degree `-j`, as the
homology of a torus.

## Main results

* `HeegaardFloer.TorusNormalisation.card_quotientHomology_grid`: the orders of the homology groups.
-/

noncomputable section

namespace HeegaardFloer.TorusNormalisation

open FloerAnalysis.Link MvPolynomial Grid Grid.Diagram

/-- The order of a vector space over the field with two elements of dimension `k.choose (-e)`. -/
def torusCard (k : ℕ) (e : ℤ) : ℕ :=
  if 0 < e then 1 else 2 ^ k.choose (-e).toNat

/-- The rule of Pascal's triangle. -/
theorem torusCard_succ (k : ℕ) (e : ℤ) :
    torusCard (k + 1) e = torusCard k e * torusCard k (e + 1) := by
  unfold torusCard
  rcases lt_trichotomy e 0 with h | rfl | h
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, e = -(j + 1 : ℤ) := ⟨(-e - 1).toNat, by omega⟩
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), ← pow_add,
      show (- -((j : ℤ) + 1)).toNat = j + 1 by omega,
      show (-(-((j : ℤ) + 1) + 1)).toNat = j by omega, Nat.choose_succ_succ, add_comm]
  · simp
  · rw [if_pos h, if_pos h, if_pos (by omega)]

variable {m : ℕ} (G : Diagram (m + 2)) {ι σ : Type} [DecidableEq ι] (u : σ → Fin (m + 2))
  {g : σ → ι → ℚ} {ε s₀ : ι → ℚ}
  {L : ℤ × (ι → ℚ) → AddSubgroup (Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2))}

/-- A linear map that lowers the degree by one keeps the images of the variables. -/
theorem map_mem_modPart (hg : ∀ k, 0 ≤ g k)
    (hL : ∀ i, s₀ ≤ i.2 → ∀ c, c ∈ L i ↔ c ∈ G.maslovPiece (ZMod 2) i.1)
    (H : (Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2))
      →ₗ[MvPolynomial (Fin (m + 2)) (ZMod 2)]
        (Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)))
    (hH : ∀ e : ℤ, ∀ z ∈ G.maslovPiece (ZMod 2) e, H z ∈ G.maslovPiece (ZMod 2) (e - 1)) :
    ∀ (l : List σ) {i i' : ℤ × (ι → ℚ)}, s₀ ≤ i.2 → s₀ ≤ i'.2 → i'.1 = i.1 - 1 → ∀ c,
      c ∈ modPart (levelShift g ε) L (monomialOp u) (l.map Sum.inl) i →
        H c ∈ modPart (levelShift g ε) L (monomialOp u) (l.map Sum.inl) i'
  | [], i, i', _, _, _, c, hc => by
    rw [List.map_nil, modPart, AddSubgroup.mem_bot] at hc ⊢
    rw [hc, map_zero]
  | μ :: l, i, i', hi, hi', he, c, hc => by
    obtain ⟨r, hr, _, ⟨b, hb, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hc
    rw [map_add]
    refine AddSubgroup.add_mem_sup (map_mem_modPart hg hL H hH l hi hi' he r hr) ⟨H b, ?_, ?_⟩
    · have h1 := (hL _ (hi.trans (le_add_of_nonneg_right (hg μ))) b).1 hb
      refine (hL _ (hi'.trans (le_add_of_nonneg_right (hg μ))) _).2 ?_
      have h2 := hH _ b h1
      simp only [Prod.fst_add, levelShift, he] at h2 ⊢
      rwa [show i.1 - 1 + 2 = i.1 + 2 - 1 by ring]
    · exact (H.map_smul (X (u μ)) b).symm

/-- A chain whose differential is a multiple of a variable is a cycle up to multiples of the
variable. -/
theorem exists_cycle_add_X_smul (μ : Fin (m + 2)) {e : ℤ}
    {c b : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
    (hc : c ∈ G.maslovPiece (ZMod 2) e) (hb : b ∈ G.maslovPiece (ZMod 2) (e + 1))
    (h : (X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) • b =
      G.differential (ZMod 2) (fun _ => 1) c) :
    ∃ z ∈ G.maslovPiece (ZMod 2) e, G.differential (ZMod 2) (fun _ => 1) z = 0 ∧
      ∃ b ∈ G.maslovPiece (ZMod 2) (e + 2),
        c = z + (X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) • b := by
  have hdd : G.differential (ZMod 2) (fun _ => 1) (G.differential (ZMod 2) (fun _ => 1) c) = 0 :=
    LinearMap.congr_fun
      (G.differential_comp_differential_of_two_eq_zero (ZMod 2) rfl fun _ => 1) c
  have h1 := ((G.differential (ZMod 2) fun _ => 1).map_smul (X μ) b).symm.trans
    ((congrArg _ h).trans hdd)
  have hdb : G.differential (ZMod 2) (fun _ => 1) b = 0 := Finsupp.ext fun x =>
    (mul_eq_zero.1 (DFunLike.congr_fun h1 x)).resolve_left (X_ne_zero μ)
  obtain ⟨b', hb', rfl⟩ := G.exists_mem_maslovPiece_differential_eq hb
    (G.mem_range_differential_of_X_pow_smul μ 1 hdb (by rw [pow_one, h]; exact ⟨c, rfl⟩))
  rw [show e + 1 + 1 = e + 2 by ring] at hb'
  refine ⟨c - (X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) • b', sub_mem hc ?_, ?_, b', hb',
    (sub_add_cancel _ _).symm⟩
  · simpa using G.X_smul_mem_maslovPiece (ZMod 2) μ hb'
  · rw [map_sub, map_smul, h, sub_self]

/-- A cycle that the top state does not detect is a boundary up to multiples of a variable. -/
theorem exists_X_smul_add_differential (μ : Fin (m + 2)) {e : ℤ}
    {z : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
    (hz : z ∈ G.maslovPiece (ZMod 2) e) (hdz : G.differential (ZMod 2) (fun _ => 1) z = 0)
    (h : G.topCoeff z = 0) :
    ∃ b ∈ G.maslovPiece (ZMod 2) (e + 2), ∃ y ∈ G.maslovPiece (ZMod 2) (e + 1),
      z = (X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) • b +
        G.differential (ZMod 2) (fun _ => 1) y := by
  rcases le_or_gt 0 e with he | he
  · obtain ⟨y, hy, rfl⟩ := G.exists_differential_eq he hz hdz h
    exact ⟨0, zero_mem _, y, hy, by rw [smul_zero, zero_add]⟩
  by_cases hr : z ∈ LinearMap.range (G.differential (ZMod 2) fun _ => 1)
  · obtain ⟨y, hy, rfl⟩ := G.exists_mem_maslovPiece_differential_eq hz hr
    exact ⟨0, zero_mem _, y, hy, by rw [smul_zero, zero_add]⟩
  obtain ⟨⟨k, hk⟩, -⟩ := G.sub_mem_range_differential hz hz hdz hdz hr hr
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, e = -2 * ((j : ℤ) + 1) := ⟨(-k - 1).toNat, by omega⟩
  obtain ⟨t, ht, hdt, ht1⟩ := G.exists_cycle_topCoeff_eq_one
  have hpow : ∀ i : ℕ, (X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ i • t ∈
      G.maslovPiece (ZMod 2) (-2 * i) := fun i => by
    induction i with
    | zero => simpa using ht
    | succ i ih =>
      rw [pow_succ', mul_smul]
      convert G.X_smul_mem_maslovPiece (ZMod 2) μ ih using 2
      push_cast
      ring
  have hnot : (X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ (j + 1) • t ∉
      LinearMap.range (G.differential (ZMod 2) fun _ => 1) := fun h' => by
    obtain ⟨y, rfl⟩ := G.mem_range_differential_of_X_pow_smul μ (j + 1) hdt h'
    rw [G.topCoeff_differential] at ht1
    exact absurd ht1 (by decide)
  have hj := hpow (j + 1)
  push_cast at hj
  obtain ⟨-, hr'⟩ := G.sub_mem_range_differential hz hj hdz (by rw [map_smul, hdt, smul_zero]) hr
    hnot
  obtain ⟨y, hy, hy'⟩ := G.exists_mem_maslovPiece_differential_eq (sub_mem hz hj) hr'
  refine ⟨(X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ j • t, ?_, y, hy, ?_⟩
  · convert hpow j using 2
    ring
  · rw [hy', smul_smul, ← pow_succ', add_sub_cancel]

/-- The homology modulo one variable. -/
theorem card_quotientHomology_singleton (hg : ∀ k, 0 ≤ g k)
    (hL : ∀ i, s₀ ≤ i.2 → ∀ c, c ∈ L i ↔ c ∈ G.maslovPiece (ZMod 2) i.1) (μ : σ)
    {i : ℤ × (ι → ℚ)} (hi : s₀ ≤ i.2) :
    Nat.card (quotientHomology (degreeShift ι) L
      (modPart (levelShift g ε) L (monomialOp u) [.inl μ])
      (G.differential (ZMod 2) fun _ => 1).toAddMonoidHom i) = torusCard 0 i.1 := by
  set d := (G.differential (ZMod 2) fun _ => 1).toAddMonoidHom with hd
  rw [card_quotientHomology]
  set R := modPart (levelShift g ε) L (monomialOp u) [Sum.inl μ] with hR
  have hRmem : ∀ j c, s₀ ≤ j.2 → (c ∈ R j ↔ ∃ b ∈ G.maslovPiece (ZMod 2) (j.1 + 2),
      (X (u μ) : MvPolynomial (Fin (m + 2)) (ZMod 2)) • b = c) := fun j c hj => by
    have h1 := hL (j + levelShift g ε (.inl μ)) (hj.trans (le_add_of_nonneg_right (hg μ)))
    constructor
    · intro h
      obtain ⟨r, hr, _, ⟨b, hb, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 h
      rw [modPart, AddSubgroup.mem_bot] at hr
      exact ⟨b, (h1 b).1 hb, by rw [hr, zero_add]; rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact AddSubgroup.mem_sup_right ⟨b, (h1 b).2 hb, rfl⟩
  have hi1 : s₀ ≤ (i - degreeShift ι).2 := by simpa using hi
  have hi2 : s₀ ≤ (i + degreeShift ι).2 := by simpa using hi
  have key : ∀ c ∈ L i ⊓ (R (i - degreeShift ι)).comap d, G.topCoeff c = 0 →
      c ∈ R i ⊔ (L (i + degreeShift ι)).map d := fun c ⟨hc, hdc⟩ h0 => by
    obtain ⟨b, hb, hbc⟩ := (hRmem _ _ hi1).1 hdc
    obtain ⟨z, hz, hdz, b', hb', rfl⟩ := exists_cycle_add_X_smul G (u μ) ((hL i hi c).1 hc)
      (by convert hb using 2; simp; ring) hbc
    rw [map_add, G.topCoeff_X_smul, add_zero] at h0
    obtain ⟨b'', hb'', y, hy, rfl⟩ := exists_X_smul_add_differential G (u μ) hz hdz h0
    rw [add_right_comm, ← smul_add]
    exact AddSubgroup.add_mem_sup ((hRmem i _ hi).2 ⟨_, add_mem hb'' hb', rfl⟩)
      ⟨y, (hL _ hi2 y).2 hy, rfl⟩
  by_cases he : i.1 = 0
  · obtain ⟨t, ht, hdt, ht1⟩ := G.exists_cycle_topCoeff_eq_one
    have hBZ : (R i ⊔ (L (i + degreeShift ι)).map d) ⊓ (L i ⊓ (R (i - degreeShift ι)).comap d) =
        G.topCoeff.ker ⊓ (L i ⊓ (R (i - degreeShift ι)).comap d) := by
      ext c
      refine and_congr_left fun hc => ⟨fun h => ?_, key c hc⟩
      obtain ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 h
      obtain ⟨b, hb, rfl⟩ := (hRmem i r hi).1 hr
      change G.topCoeff _ = 0
      rw [map_add, G.topCoeff_X_smul, zero_add]
      exact G.topCoeff_differential y
    have ht' : t ∈ L i ⊓ (R (i - degreeShift ι)).comap d := ⟨(hL i hi t).2 (he ▸ ht), by
      change G.differential (ZMod 2) (fun _ => 1) t ∈ R _
      rw [hdt]
      exact zero_mem _⟩
    rw [← AddSubgroup.inf_relIndex_right, hBZ, AddSubgroup.inf_relIndex_right,
      AddSubgroup.relIndex_ker, he]
    have htop : (L i ⊓ (R (i - degreeShift ι)).comap d).map G.topCoeff = ⊤ :=
      (AddSubgroup.eq_top_iff' _).2 fun a => by
        rcases zmod_two_eq_zero_or_one a with rfl | rfl
        · exact zero_mem _
        · exact ⟨t, ht', ht1⟩
    rw [htop]
    simp [torusCard]
  · have h1 : torusCard 0 i.1 = 1 := by
      unfold torusCard
      split_ifs with h
      · rfl
      · rw [Nat.choose_eq_zero_of_lt (by omega), pow_zero]
    rw [h1, AddSubgroup.relIndex_eq_one]
    exact fun c hc => key c hc (G.topCoeff_eq_zero_of_ne he ((hL i hi c).1 hc.1))

/-- **The grid complex modulo variables.**  Modulo the variables of `k + 1` distinct columns the
homology has the dimensions of the homology of a torus of dimension `k`. -/
theorem card_quotientHomology_grid (hg : ∀ k, 0 ≤ g k)
    (hL : ∀ i, s₀ ≤ i.2 → ∀ c, c ∈ L i ↔ c ∈ G.maslovPiece (ZMod 2) i.1)
    (hX : IsOperatorComplex (degreeShift ι) (levelShift g ε) L
      (G.differential (ZMod 2) fun _ => 1).toAddMonoidHom (monomialOp u)) :
    ∀ (μ : σ) (l : List σ),
      IsRegularList (levelShift g ε) L (monomialOp (G := Equiv.Perm (Fin (m + 2))) u)
        ((μ :: l).map Sum.inl) → ∀ i : ℤ × (ι → ℚ), s₀ ≤ i.2 →
      Nat.card (quotientHomology (degreeShift ι) L
        (modPart (levelShift g ε) L (monomialOp u) ((μ :: l).map Sum.inl))
        (G.differential (ZMod 2) fun _ => 1).toAddMonoidHom i) = torusCard l.length i.1
  | μ, [], _, i, hi => card_quotientHomology_singleton G u hg hL μ hi
  | ν, μ :: l, hreg, i, hi => by
    obtain ⟨H, hH, -, hHM, -⟩ := (shifted G.O).exists_totalHomotopy
      (shifted_comp_eq G.O (u ν) (u μ))
    rw [differential_eq_of_O_eq (G := G) (G' := shifted G.O) rfl] at hH
    simp only [maslovPiece_eq_of_O_eq (G := G) (G' := shifted G.O) rfl] at hHM
    have hv : ∀ (k : σ) (j : ℤ × (ι → ℚ)), s₀ ≤ j.2 →
        s₀ ≤ (j + levelShift g ε (.inl k)).2 := fun k j hj =>
      hj.trans (le_add_of_nonneg_right (hg k))
    have hδ : (i + levelShift g ε (.inl ν) - degreeShift ι).1 = i.1 + 1 := by
      simp [levelShift]
      ring
    have hiδ : s₀ ≤ (i + levelShift g ε (.inl ν) - degreeShift ι).2 := by
      simpa using hv ν i hi
    refine (card_quotientHomology_sup_map hX (hX.modPart_le _) (hX.d_mem_modPart _) (.inl ν)
      (hX.op_mem_modPart _ _) hreg.2 fun i' hi' c hc hdc => ?_).trans ?_
    · have h0 : s₀ ≤ i'.2 := by rcases hi' with rfl | rfl <;> simpa using hi
      have hc' := (hL _ (hv ν i' h0) c).1 hc
      have h2 : (X (u ν) : MvPolynomial (Fin (m + 2)) (ZMod 2)) • c =
          (X (u μ) : MvPolynomial (Fin (m + 2)) (ZMod 2)) • c +
            H (G.differential (ZMod 2) (fun _ => 1) c) +
              G.differential (ZMod 2) (fun _ => 1) (H c) := by
        rw [add_assoc, add_comm (H _), hH c, add_smul, add_left_comm, hX.add_self, add_zero]
      change (X (u ν) : MvPolynomial (Fin (m + 2)) (ZMod 2)) • c ∈ _
      rw [h2]
      refine AddSubgroup.add_mem_sup (add_mem ?_ ?_) ⟨H c, (hL _ ?_ _).2 ?_, rfl⟩
      · exact op_mem_modPart (op := monomialOp u) (ω := .inl μ) ((hL _ (hv μ i' h0) c).2 hc')
          (by simp)
      · exact map_mem_modPart G u hg hL H hHM _ (by simpa using hv ν i' h0) h0
          (by simp [levelShift]; ring) _ hdc
      · simpa using h0
      · convert hHM _ c hc' using 2
        simp [levelShift]
        ring
    · rw [List.length_cons, torusCard_succ, ← hδ]
      exact congrArg₂ _ (card_quotientHomology_grid hg hL hX μ l hreg.1 i hi)
        (card_quotientHomology_grid hg hL hX μ l hreg.1 _ hiδ)

end HeegaardFloer.TorusNormalisation
