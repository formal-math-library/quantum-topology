/-
The exchange of a charge and a flux of the toric code.
-/
import Canon.Lemmas.FurtherTheory.WalkerWangExchange.ToricSectors
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.ExchangeLaws

/-!
# The exchange of charge and flux

Any transporter of a string sector into a pushed cone differs from the product of two strings by
an element of the auxiliary algebra that commutes with the outside of that cone. Such an element
commutes with the strings of every cone apart from it, and two of them for apart cones commute,
their matrices moving disjoint sets of bits by even numbers of each kind. So the exchange of a
charge and a flux is the sign of crossing their two pairs of rays, which changes with the
orientation.

## Main definitions

* `FurtherTheory.WalkerWangExchange.Apart`: two cones with one apex and separated arcs.
* `FurtherTheory.WalkerWangExchange.CommutesOutside`: commutation with the outside of a cone.

## Main results

* `FurtherTheory.WalkerWangExchange.isExchange_stringSector`: the exchange of the two kinds.
* `FurtherTheory.WalkerWangExchange.exists_charged_exchange`: a charged example with `-1` for
  one orientation and `1` for the other.
-/

open HigherFusion.WalkerWang Quantum.Lattice

open scoped Classical

namespace FurtherTheory.WalkerWangExchange

/-- Two cones with one apex whose arcs are separated. -/
def Apart (C C' : Cone south) : Prop :=
  C.apex = C'.apex ∧ (C'.finish < C.start ∨ C.finish < C'.start)

/-- Being apart is symmetric. -/
theorem Apart.symm {C C' : Cone south} (h : Apart C C') : Apart C' C :=
  ⟨h.1.symm, h.2.symm⟩

/-- Cones apart have no lattice point in common. -/
theorem Apart.not_inCone {C C' : Cone south} (h : Apart C C') {p : ℤ × ℤ} (hp : InCone C p)
    (hp' : InCone C' p) : False := by
  have hd : Disjoint C.sites C'.sites := h.2.elim
    (fun h' => Cone.disjoint_sites_of_finish_le_start C C' h.1 h'.le)
    fun h' => (Cone.disjoint_sites_of_finish_le_start C' C h.1.symm h'.le).symm
  exact Set.disjoint_left.1 hd
    ((mem_sites_iff C (Sum.inl (Sum.inl ((p.1, p.2, 0), 0)))).2 hp)
    ((mem_sites_iff C' (Sum.inl (Sum.inl ((p.1, p.2, 0), 0)))).2 hp')

/-- Separated arcs stay separated when widened a little. -/
theorem Apart.exists_widen {C C' : Cone south} (h : Apart C C') :
    ∃ G G' : Cone south, G.apex = C.apex ∧ G.start < C.start ∧ C.finish < G.finish ∧
      G'.apex = C'.apex ∧ G'.start < C'.start ∧ C'.finish < G'.finish ∧
      Apart G G' ∧ Apart C G' ∧ Apart C' G := by
  obtain ⟨hapex, hsep⟩ := h
  set gap : ℝ := if C'.finish < C.start then C.start - C'.finish else C'.start - C.finish with hgap
  have hgap0 : 0 < gap := by
    rw [hgap]
    split_ifs with hc
    · linarith
    · linarith [hsep.resolve_left hc]
  set ε : ℝ := min gap (min (min (C.start - south) (south + 2 * Real.pi - C.finish))
    (min (C'.start - south) (south + 2 * Real.pi - C'.finish))) / 3 with hε
  have hε0 : 0 < ε := div_pos (lt_min hgap0 (lt_min
    (lt_min (by linarith [C.lt_start]) (by linarith [C.finish_lt]))
    (lt_min (by linarith [C'.lt_start]) (by linarith [C'.finish_lt])))) (by norm_num)
  have h₀ : 3 * ε = min gap (min (min (C.start - south) (south + 2 * Real.pi - C.finish))
    (min (C'.start - south) (south + 2 * Real.pi - C'.finish))) := by rw [hε]; ring
  have hg : 3 * ε ≤ gap := h₀ ▸ min_le_left _ _
  have h₁ : 3 * ε ≤ C.start - south :=
    h₀ ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ : 3 * ε ≤ south + 2 * Real.pi - C.finish :=
    h₀ ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ : 3 * ε ≤ C'.start - south :=
    h₀ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ : 3 * ε ≤ south + 2 * Real.pi - C'.finish :=
    h₀ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let G : Cone south := ⟨C.apex, C.start - ε, C.finish + ε, by linarith,
    by linarith [C.start_lt_finish], by linarith⟩
  let G' : Cone south := ⟨C'.apex, C'.start - ε, C'.finish + ε, by linarith,
    by linarith [C'.start_lt_finish], by linarith⟩
  refine ⟨G, G', rfl, show C.start - ε < C.start by linarith,
    show C.finish < C.finish + ε by linarith, rfl, show C'.start - ε < C'.start by linarith,
    show C'.finish < C'.finish + ε by linarith, ⟨hapex, ?_⟩, ⟨hapex, ?_⟩, ⟨hapex.symm, ?_⟩⟩
  all_goals
    by_cases hc : C'.finish < C.start
    · rw [hgap, if_pos hc] at hg
      first
        | exact Or.inl (show C'.finish + ε < C.start - ε by linarith)
        | exact Or.inl (show C'.finish + ε < C.start by linarith)
        | exact Or.inr (show C'.finish < C.start - ε by linarith)
    · rw [hgap, if_neg hc] at hg
      first
        | exact Or.inr (show C.finish + ε < C'.start - ε by linarith)
        | exact Or.inr (show C.finish < C'.start - ε by linarith)
        | exact Or.inl (show C.finish + ε < C'.start by linarith)

/-- A direction inside two cones has a ray far out in both. -/
theorem exists_rayIn_two (G D : Cone south) {φ : ℝ} (hG : G.start < φ) (hG' : φ < G.finish)
    (hD : D.start < φ) (hD' : φ < D.finish) (hn : φ ≠ Real.pi / 2) :
    ∃ r, RayIn G r ∧ RayIn D r := by
  obtain ⟨R, hR⟩ := rayIn_of_near G hG hG' 1
  obtain ⟨R', hR'⟩ := rayIn_of_near D hD hD' (1 + ‖apexComplex G - apexComplex D‖)
  obtain ⟨v, hv⟩ := exists_round (apexComplex G + ((max R R' : ℝ) : ℂ) * dirVec φ)
  let r : Ray := ⟨v, φ, G.lt_start.trans hG, hG'.trans G.finish_lt, hn⟩
  refine ⟨r, hR r (max R R') le_rfl le_rfl (le_max_left _ _) hv,
    hR' r (max R R') le_rfl le_rfl (le_max_right _ _) ?_⟩
  have e : toComplex r.start - (apexComplex D + ((max R R' : ℝ) : ℂ) * dirVec r.angle) =
      (toComplex v - (apexComplex G + ((max R R' : ℝ) : ℂ) * dirVec φ)) +
        (apexComplex G - apexComplex D) := by
    change toComplex v - (apexComplex D + _ * dirVec φ) = _
    ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add hv le_rfl)

/-- An operator commutes with the products outside a cone. -/
def CommutesOutside (y : ToricSpace →L[ℂ] ToricSpace) (C : Cone south) : Prop :=
  ∀ P ∈ localPaulis (conePoints C)ᶜ, Commute y (shift P)

/-- Outside a cone is outside a smaller one. -/
theorem CommutesOutside.of_push {y : ToricSpace →L[ℂ] ToricSpace} {C : Cone south} {t : ℝ}
    (ht : 0 ≤ t) (h : CommutesOutside y (C.push t)) : CommutesOutside y C := fun P hP =>
  h P (localPaulis_mono (Set.compl_subset_compl.2
    fun _ hp => inCone_of_sites_subset (C.sites_push_subset ht) hp) hP)

/-- Two transporters into one cone differ by what commutes with its outside. -/
theorem commutesOutside_of_transporters {ρ : toricAux →⋆ₐ[ℂ] toricAux} {C : Cone south}
    {u u₀ : toricAux} (hu : IsTransporter isQuasiLocal_toric toricRep ρ C u)
    (hu₀ : IsTransporter isQuasiLocal_toric toricRep ρ C u₀) :
    CommutesOutside ((u * star u₀ : toricAux) : ToricSpace →L[ℂ] ToricSpace) C := by
  intro P hP
  obtain ⟨a, ha, he⟩ := exists_apply_eq_shift hP
  set x : toricAux := ⟨shift P, shift_mem_aux hP⟩ with hx
  have hout : x ∈ outsideElements isQuasiLocal_toric toricRep C := Or.inl ⟨a, ha, he.symm⟩
  have e : u * star u₀ * x = x * (u * star u₀) := by
    rw [mul_assoc, hu₀.apply_star hout, ← mul_assoc, hu.apply_mul hout, mul_assoc]
  exact congrArg Subtype.val e

/-- **Strings apart.** An element of the auxiliary algebra that commutes with the outside of a
cone commutes with the strings of the rays in every cone apart from it. -/
theorem commute_string_of_apart {C G : Cone south} (h : Apart C G)
    {y : ToricSpace →L[ℂ] ToricSpace} (hy : y ∈ toricAux) (hout : CommutesOutside y C)
    (flux : Bool) {d : Ray} (hd : RayIn G d) : Commute (stringOp flux d) y := by
  have hsupply : ∀ D : Cone south, ∃ (G' : Cone south) (r : Ray), RayIn G' d ∧ RayIn G' r ∧
      Apart C G' ∧ ∀ p ∈ conePoints D, ¬r.InTube p := by
    intro D
    have hπ := Real.pi_pos
    have hnorth : south < Real.pi / 2 ∧ Real.pi / 2 < south + 2 * Real.pi :=
      ⟨by simp only [south]; linarith, by simp only [south]; linarith⟩
    obtain ⟨hapex, hsep | hsep⟩ := h
    · -- the arc of `G` comes first, so a ray towards the south from the east is apart
      set s : ℝ := min (min D.start G.start) (Real.pi / 2) with hs
      have hs0 : south < s := lt_min (lt_min D.lt_start G.lt_start) hnorth.1
      have hs1 : s ≤ D.start := (min_le_left _ _).trans (min_le_left _ _)
      have hs2 : s ≤ G.start := (min_le_left _ _).trans (min_le_right _ _)
      have hs3 : s ≤ Real.pi / 2 := min_le_right _ _
      set φ : ℝ := (south + s) / 2 with hφ
      let G' : Cone south := ⟨G.apex, (south + φ) / 2, G.finish, by linarith,
        by linarith [G.start_lt_finish], G.finish_lt⟩
      let D₀ : Cone south := ⟨D.apex, (south + φ) / 2, s, by linarith, by linarith,
        by linarith [D.start_lt_finish, D.finish_lt]⟩
      obtain ⟨r, hrG, hrD⟩ := exists_rayIn_two G' D₀ (φ := φ)
        (show (south + φ) / 2 < φ by linarith) (show φ < G.finish by linarith [G.start_lt_finish])
        (show (south + φ) / 2 < φ by linarith) (show φ < s by linarith)
        (fun e => by linarith)
      refine ⟨G', r, hd.mono rfl (show (south + φ) / 2 ≤ G.start by linarith) le_rfl, hrG,
        ⟨hapex, Or.inl hsep⟩, fun p hp ht => ?_⟩
      exact Set.disjoint_left.1 (Cone.disjoint_sites_of_finish_le_start D D₀ rfl hs1)
        ((mem_sites_iff D (Sum.inl (Sum.inl ((p.1, p.2, 0), 0)))).2 hp)
        ((mem_sites_iff D₀ (Sum.inl (Sum.inl ((p.1, p.2, 0), 0)))).2 (hrD.inCone p ht))
    · -- the arc of `G` comes last, so a ray towards the south from the west is apart
      set s : ℝ := max (max D.finish G.finish) (Real.pi / 2) with hs
      have hs0 : s < south + 2 * Real.pi := max_lt (max_lt D.finish_lt G.finish_lt) hnorth.2
      have hs1 : D.finish ≤ s := (le_max_left _ _).trans (le_max_left _ _)
      have hs2 : G.finish ≤ s := (le_max_right _ _).trans (le_max_left _ _)
      have hs3 : Real.pi / 2 ≤ s := le_max_right _ _
      set φ : ℝ := (s + (south + 2 * Real.pi)) / 2 with hφ
      let G' : Cone south := ⟨G.apex, G.start, (φ + (south + 2 * Real.pi)) / 2, G.lt_start,
        by linarith [G.start_lt_finish], by linarith⟩
      let D₀ : Cone south := ⟨D.apex, s, (φ + (south + 2 * Real.pi)) / 2,
        by linarith [D.start_lt_finish, D.lt_start], by linarith, by linarith⟩
      obtain ⟨r, hrG, hrD⟩ := exists_rayIn_two G' D₀ (φ := φ)
        (show G.start < φ by linarith [G.start_lt_finish])
        (show φ < (φ + (south + 2 * Real.pi)) / 2 by linarith)
        (show s < φ by linarith) (show φ < (φ + (south + 2 * Real.pi)) / 2 by linarith)
        (fun e => by linarith)
      refine ⟨G', r, hd.mono rfl le_rfl
        (show G.finish ≤ (φ + (south + 2 * Real.pi)) / 2 by linarith), hrG,
        ⟨hapex, Or.inr hsep⟩, fun p hp ht => ?_⟩
      exact Set.disjoint_left.1 (Cone.disjoint_sites_of_finish_le_start D₀ D rfl hs1)
        ((mem_sites_iff D₀ (Sum.inl (Sum.inl ((p.1, p.2, 0), 0)))).2 (hrD.inCone p ht))
        ((mem_sites_iff D (Sum.inl (Sum.inl ((p.1, p.2, 0), 0)))).2 hp)
  have hfix : stringConj flux d y = y := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨z, ⟨D, hz⟩, hyz⟩ := Metric.mem_closure_iff.1
      (dense_cone (hι := isQuasiLocal_toric) (π := toricRep) (⟨y, hy⟩ : toricAux)) (ε / 2)
      (half_pos hε)
    replace hyz : ‖y - (z : ToricSpace →L[ℂ] ToricSpace)‖ < ε / 2 := by
      rwa [dist_eq_norm] at hyz
    obtain ⟨G', r, hd', hr', hap, hmiss⟩ := hsupply D
    set L := stringOp flux d * stringOp flux r with hL
    have hLu : L ∈ unitary (ToricSpace →L[ℂ] ToricSpace) :=
      mul_mem (stringOp_mem_unitary flux d) (stringOp_mem_unitary flux r)
    have hLy : L * y * star L = y := by
      have hc : Commute y L := commute_region
        (fun P hP => hout P (localPaulis_mono (fun p hp hpC => hap.not_inCone hpC hp) hP))
        (stringOp_mul_mem_region flux hd' hr')
      rw [← hc.eq, mul_assoc, Unitary.mul_star_self_of_mem hLu, mul_one]
    have hLz : stringConj flux d z = L * z * star L :=
      stringConj_eq_pair flux (commute_stringOp_region flux hmiss hz)
    have e : stringConj flux d y - y = stringConj flux d (y - z) + L * (z - y) * star L := by
      rw [map_sub, hLz, mul_sub, sub_mul, hLy]
      abel
    have hn₁ : ‖stringConj flux d (y - z)‖ = ‖y - (z : ToricSpace →L[ℂ] ToricSpace)‖ := by
      rw [stringConj_apply, CStarRing.norm_mul_mem_unitary _ (stringOp_mem_unitary flux d),
        CStarRing.norm_mem_unitary_mul _ (stringOp_mem_unitary flux d)]
    have hn₂ : ‖L * ((z : ToricSpace →L[ℂ] ToricSpace) - y) * star L‖ =
        ‖y - (z : ToricSpace →L[ℂ] ToricSpace)‖ := by
      rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hLu),
        CStarRing.norm_mem_unitary_mul _ hLu, norm_sub_rev]
    rw [dist_eq_norm, e]
    linarith [norm_add_le (stringConj flux d (y - z))
      (L * ((z : ToricSpace →L[ℂ] ToricSpace) - y) * star L)]
  rw [stringConj_apply] at hfix
  change stringOp flux d * y = y * stringOp flux d
  conv_rhs => rw [← hfix]
  rw [mul_assoc _ (stringOp flux d) (stringOp flux d), stringOp_mul_self, mul_one]

section Locality

/-- The bits at most one step from a cone. -/
def nearBits (C : Cone south) : Set Qubit :=
  {k | ∃ p : ℤ × ℤ, |p.1 - (planePoint k.1).1| ≤ 1 ∧ |p.2 - (planePoint k.1).2| ≤ 1 ∧ InCone C p}

/-- An element of the auxiliary algebra that commutes with the outside of a cone changes only
bits near it, and an even number of each kind. -/
theorem support_and_parity {y : ToricSpace →L[ℂ] ToricSpace} (hy : y ∈ toricAux) {C : Cone south}
    (hout : CommutesOutside y C) {σ τ : Bits Qubit} (hne : coeff y σ τ ≠ 0) :
    ↑(σ + τ).support ⊆ nearBits C ∧ ∀ flux, (totalParity flux).2 (σ + τ) = 0 := by
  have key : ∀ g : Bits Qubit →ₗ[ZMod 2] ZMod 2, Commute y (shift ((0, g) : Pauli Qubit)) →
      g (σ + τ) = 0 := by
    intro g hg
    have e := (commute_shift_iff y ((0, g) : Pauli Qubit)).1 hg σ τ
    simp only [add_zero] at e
    rw [← map_add] at e
    have hs : signOf (g (σ + τ)) = 1 :=
      mul_right_cancel₀ hne (e.symm.trans (one_mul _).symm)
    rcases eq_zero_or_one (g (σ + τ)) with h0 | h1
    · exact h0
    · rw [h1, signOf_one] at hs
      norm_num at hs
  refine ⟨fun k hk => by_contra fun hnear => ?_, fun flux => key _ ?_⟩
  · exact Finsupp.mem_support_iff.1 hk (key (coordinate k) (hout _
      (coordinate_mem k fun p h₁ h₂ hp => hnear ⟨p, h₁, h₂, hp⟩)))
  · exact (commute_aux (y := shift (totalParity flux)) (fun P hP => commute_shift
      (pairing_localPaulis (fun q _ => pairing_totalParity_gen flux q) P hP)) hy).symm

/-- In a pushed cone the bits lie in a widened cone and start rays of it. -/
theorem exists_ray_of_nearBits {C G : Cone south} (ha : G.apex = C.apex)
    (hs : G.start < C.start) (hf : C.finish < G.finish) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t, N ≤ t → ∀ k ∈ nearBits (C.push t),
      InCone G (planePoint k.1) ∧ ∃ r : Ray, RayIn G r ∧ r.start = planePoint k.1 := by
  set l : ℝ := (G.start + C.start) / 2 with hl
  set h : ℝ := (C.finish + G.finish) / 2 with hh
  have hGl : G.start < l := by linarith
  have hhG : h < G.finish := by linarith
  obtain ⟨R₁, hR₁⟩ := inCone_of_near G hGl hhG 4
  obtain ⟨R₂, hR₂⟩ := rayIn_of_near G hGl hhG 4
  have hδ : 0 < min (C.start - l) (h - C.finish) := lt_min (by linarith) (by linarith)
  set R : ℝ := max (max R₁ R₂) (max 1 (1 / min (C.start - l) (h - C.finish))) with hR
  obtain ⟨N, hN0, hN⟩ := exists_of_inCone_push C R
  refine ⟨N, hN0, fun t ht k ⟨p, hp₁, hp₂, hp⟩ => ?_⟩
  obtain ⟨u, ⟨hu₁, hu₂⟩, ρ, hρ, hpu⟩ := hN t ht p hp
  have hρ1 : 1 ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hρ
  have hρinv : ρ⁻¹ ≤ min (C.start - l) (h - C.finish) := by
    have := ((le_max_right 1 _).trans (le_max_right (max R₁ R₂) _)).trans hρ
    rw [div_le_iff₀ hδ] at this
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hρ0 : 0 ≤ ρ⁻¹ := inv_nonneg.2 (by linarith)
  set u' : ℝ := if u = Real.pi / 2 then u + ρ⁻¹ else u with hu'
  have hu'₁ : l ≤ u' ∧ u' ≤ h := by
    rw [hu']
    split_ifs <;>
      constructor <;> linarith [min_le_left (C.start - l) (h - C.finish),
        min_le_right (C.start - l) (h - C.finish)]
  have hu'n : u' ≠ Real.pi / 2 := by
    rw [hu']
    split_ifs with e
    · intro e'
      have : 0 < ρ⁻¹ := inv_pos.2 (by linarith)
      linarith
    · exact e
  have hdir : ‖dirVec u - dirVec u'‖ ≤ |u - u'| := by
    have e : dirVec u - dirVec u' =
        dirVec u' * (Complex.exp (Complex.I * ((u - u' : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, dirVec, dirVec, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [e, norm_mul, dirVec, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq (Real.norm_eq_abs _))
  have hapex : apexComplex G = apexComplex C := by simp [apexComplex, ha]
  have hclose : ‖toComplex (planePoint k.1) - (apexComplex G + (ρ : ℂ) * dirVec u')‖ ≤ 4 := by
    have e : toComplex (planePoint k.1) - (apexComplex G + (ρ : ℂ) * dirVec u') =
        (toComplex (planePoint k.1) - toComplex p) + (ρ : ℂ) * (dirVec u - dirVec u') := by
      rw [hapex, hpu]
      ring
    have h1 : ‖toComplex (planePoint k.1) - toComplex p‖ ≤ 2 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have i₁ : |((planePoint k.1).1 : ℝ) - p.1| ≤ 1 := by
        rw [abs_sub_comm]; exact_mod_cast hp₁
      have i₂ : |((planePoint k.1).2 : ℝ) - p.2| ≤ 1 := by
        rw [abs_sub_comm]; exact_mod_cast hp₂
      simp only [toComplex, Complex.sub_re, Complex.sub_im]
      linarith
    have h2 : ‖(ρ : ℂ) * (dirVec u - dirVec u')‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_of_nonneg (by linarith)]
      have hd : |u - u'| ≤ ρ⁻¹ := by
        rw [hu']
        split_ifs
        · rw [sub_add_cancel_left, abs_neg, abs_of_nonneg hρ0]
        · simpa using hρ0
      calc ρ * ‖dirVec u - dirVec u'‖ ≤ ρ * ρ⁻¹ :=
            mul_le_mul_of_nonneg_left (hdir.trans hd) (by linarith)
        _ = 1 := mul_inv_cancel₀ (by linarith)
    rw [e]
    linarith [norm_add_le (toComplex (planePoint k.1) - toComplex p)
      ((ρ : ℂ) * (dirVec u - dirVec u'))]
  have hρR : max R₁ R₂ ≤ ρ := (le_max_left _ _).trans hρ
  exact ⟨hR₁ _ u' ρ hu'₁.1 hu'₁.2 ((le_max_left _ _).trans hρR) hclose,
    ⟨planePoint k.1, u', by linarith [G.lt_start], by linarith [G.finish_lt], hu'n⟩,
    hR₂ _ ρ hu'₁.1 hu'₁.2 ((le_max_right _ _).trans hρR) hclose, rfl⟩

/-- A product for one bit from a cone: its string, or for a free bit its second operator. -/
def IsBitString (G : Cone south) (k : Qubit) (P : Pauli Qubit) : Prop :=
  P.1 = Finsupp.single k 1 ∧
    ((∃ p r, k = vertexBit p ∧ RayIn G r ∧ P = chargeString false r) ∨
      (∃ p r, k = plaqBit p ∧ RayIn G r ∧ P = chargeString true r) ∨
      IsFree k ∧ InCone G (planePoint k.1) ∧ P = (Finsupp.single k 1, 0))

/-- The bits that start rays have such products. -/
theorem exists_isBitString {G : Cone south} {k : Qubit}
    (h : InCone G (planePoint k.1) ∧ ∃ r : Ray, RayIn G r ∧ r.start = planePoint k.1) :
    ∃ P, IsBitString G k P := by
  obtain ⟨hG, r, hr, he⟩ := h
  rcases qubit_cases k with ⟨p, rfl⟩ | ⟨p, rfl⟩ | hfree
  · exact ⟨chargeString false r, by simp [chargeString, vertexString, he, (planePoint_bits p).1],
      Or.inl ⟨p, r, rfl, hr, rfl⟩⟩
  · exact ⟨chargeString true r, by simp [chargeString, plaqString, he, (planePoint_bits p).2],
      Or.inr (Or.inl ⟨p, r, rfl, hr, rfl⟩)⟩
  · exact ⟨_, rfl, Or.inr (Or.inr ⟨hfree, hG, rfl⟩)⟩

/-- An element of the auxiliary algebra that commutes with the outside of a cone commutes with
the products for the bits of a cone apart from it. -/
theorem IsBitString.commute {C G : Cone south} (h : Apart C G) {k : Qubit} {P : Pauli Qubit}
    (hP : IsBitString G k P) {y : ToricSpace →L[ℂ] ToricSpace} (hy : y ∈ toricAux)
    (hout : CommutesOutside y C) : Commute y (shift P) := by
  rcases hP.2 with ⟨p, r, -, hr, rfl⟩ | ⟨p, r, -, hr, rfl⟩ | ⟨hfree, hG, rfl⟩
  · exact (commute_string_of_apart h hy hout false hr).symm
  · exact (commute_string_of_apart h hy hout true hr).symm
  · exact hout _ (Submodule.subset_span
      ⟨k, fun hC => h.not_inCone hC hG, Or.inr (xGen_apply.2.2 k hfree).symm⟩)

/-- The order of two arcs, as a parity. -/
noncomputable def arcParity (G G' : Cone south) : ZMod 2 := if G.finish < G'.start then 1 else 0

/-- Products for bits of cones apart pair by the kinds of their bits. -/
theorem IsBitString.pairing_eq {G G' : Cone south} (h : Apart G G') {k k' : Qubit}
    {P Q : Pauli Qubit} (hP : IsBitString G k P) (hQ : IsBitString G' k' Q) :
    pairing P Q =
      arcParity G G' * ((totalParity false).2 P.1 * (totalParity true).2 Q.1) +
        (1 + arcParity G G') * ((totalParity true).2 P.1 * (totalParity false).2 Q.1) := by
  have hstrings : ∀ {r d : Ray}, RayIn G r → RayIn G' d →
      (∀ p, r.InTube p → ¬d.InTube p) ∧ r.angle ≠ d.angle ∧
        (if r.angle < d.angle then (1 : ZMod 2) else 0) = arcParity G G' := by
    intro r d hr hd
    refine ⟨fun p h₁ h₂ => h.not_inCone (hr.inCone p h₁) (hd.inCone p h₂), ?_⟩
    have := hr.start_lt
    have := hr.lt_finish
    have := hd.start_lt
    have := hd.lt_finish
    have := G.start_lt_finish
    have := G'.start_lt_finish
    rw [arcParity]
    rcases h.2 with h' | h'
    · refine ⟨fun e => by linarith, ?_⟩
      rw [if_neg (by linarith), if_neg (by linarith)]
    · refine ⟨fun e => by linarith, ?_⟩
      rw [if_pos (by linarith), if_pos h']
  rcases hP.2 with ⟨p, r, -, hr, rfl⟩ | ⟨p, r, -, hr, rfl⟩ | ⟨hfree, -, rfl⟩ <;>
    rcases hQ.2 with ⟨p', d, -, hd, rfl⟩ | ⟨p', d, -, hd, rfl⟩ | ⟨hfree', -, rfl⟩
  · rw [pairing, chargeString_sameKind, chargeString_sameKind]
    simp [totalParity, chargeString]
  · obtain ⟨h₁, h₂, h₃⟩ := hstrings hr hd
    rw [pairing_chargeString r d h₁ h₂, h₃]
    simp [totalParity, chargeString]
  · simp [pairing, totalParity, chargeString, onPlaquettes_single, onVertices_single, hfree']
  · obtain ⟨h₁, h₂, h₃⟩ := hstrings hr hd
    rw [pairing_comm, pairing_chargeString d r (fun p a b => h₁ p b a) h₂.symm,
      show (if d.angle < r.angle then (1 : ZMod 2) else 0) = 1 + arcParity G G' by
        rw [← h₃]
        rcases lt_or_gt_of_ne h₂ with hlt | hlt
        · rw [if_neg hlt.le.not_gt, if_pos hlt]; rfl
        · rw [if_pos hlt, if_neg hlt.le.not_gt, add_zero]]
    simp [totalParity, chargeString]
  · rw [pairing, chargeString_sameKind, chargeString_sameKind]
    simp [totalParity, chargeString]
  · simp [pairing, totalParity, chargeString, onPlaquettes_single, onVertices_single, hfree']
  all_goals
    simp [pairing, totalParity, chargeString, onPlaquettes_single, onVertices_single, *]

/-- The product over a set of bits of chosen products. -/
noncomputable def bitProduct (f : Qubit → Pauli Qubit) : Bits Qubit →ₗ[ZMod 2] Pauli Qubit :=
  Finsupp.linearCombination (ZMod 2) f

/-- **Elements for cones apart commute.** -/
theorem exists_commute_of_apart {C C' : Cone south} (h : Apart C C') :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t, N ≤ t → ∀ y z : ToricSpace →L[ℂ] ToricSpace, y ∈ toricAux →
      z ∈ toricAux → CommutesOutside y (C.push t) → CommutesOutside z (C'.push t) →
      Commute y z := by
  obtain ⟨G, G', hGa, hGs, hGf, hG'a, hG's, hG'f, hGG', hCG', hC'G⟩ := h.exists_widen
  obtain ⟨N, hN0, hN⟩ := exists_ray_of_nearBits hGa hGs hGf
  obtain ⟨N', hN'0, hN'⟩ := exists_ray_of_nearBits hG'a hG's hG'f
  refine ⟨max N N', hN0.trans (le_max_left _ _), fun t ht y z hy hz houty houtz => ?_⟩
  have ht₁ : N ≤ t := (le_max_left _ _).trans ht
  have ht₂ : N' ≤ t := (le_max_right _ _).trans ht
  set Q : Qubit → Pauli Qubit := fun k =>
    if hk : k ∈ nearBits (C.push t) then (exists_isBitString (hN t ht₁ k hk)).choose
    else (Finsupp.single k 1, 0) with hQ
  set P : Qubit → Pauli Qubit := fun k =>
    if hk : k ∈ nearBits (C'.push t) then (exists_isBitString (hN' t ht₂ k hk)).choose
    else (Finsupp.single k 1, 0) with hP
  have hQk : ∀ k ∈ nearBits (C.push t), IsBitString G k (Q k) := fun k hk => by
    rw [hQ]; simp only [dif_pos hk]; exact (exists_isBitString (hN t ht₁ k hk)).choose_spec
  have hPk : ∀ k ∈ nearBits (C'.push t), IsBitString G' k (P k) := fun k hk => by
    rw [hP]; simp only [dif_pos hk]; exact (exists_isBitString (hN' t ht₂ k hk)).choose_spec
  have hfst : ∀ f : Qubit → Pauli Qubit, (∀ k, (f k).1 = Finsupp.single k 1) →
      ∀ Δ : Bits Qubit, (bitProduct f Δ).1 = Δ := by
    intro f hf Δ
    have e : (LinearMap.fst (ZMod 2) (Bits Qubit) _).comp (bitProduct f) = LinearMap.id := by
      refine Finsupp.lhom_ext fun k b => ?_
      simp [bitProduct, hf]
    exact LinearMap.congr_fun e Δ
  have hQ1 : ∀ k, (Q k).1 = Finsupp.single k 1 := fun k => by
    by_cases hk : k ∈ nearBits (C.push t)
    · exact (hQk k hk).1
    · rw [hQ]; simp only [dif_neg hk]
  have hP1 : ∀ k, (P k).1 = Finsupp.single k 1 := fun k => by
    by_cases hk : k ∈ nearBits (C'.push t)
    · exact (hPk k hk).1
    · rw [hP]; simp only [dif_neg hk]
  have hcomm : ∀ (w : ToricSpace →L[ℂ] ToricSpace) (f : Qubit → Pauli Qubit) (Δ : Bits Qubit),
      (∀ k ∈ Δ.support, Commute w (shift (f k))) → Commute w (shift (bitProduct f Δ)) := by
    intro w f Δ hf
    rw [bitProduct, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_induction _ (fun R => Commute w (shift R)) (fun a b ha hb => ?_) ?_ ?_
    · rw [shift_add_eq]
      exact (ha.mul_right hb).smul_right _
    · rw [shift_zero]
      exact Commute.one_right _
    · intro k hk
      rw [(eq_zero_or_one (Δ k)).resolve_left (Finsupp.mem_support_iff.1 hk), one_smul]
      exact hf k hk
  have hAB : Disjoint (nearBits (C.push t)) (nearBits (C'.push t)) :=
    Set.disjoint_left.2 fun k hk hk' => hGG'.not_inCone (hN t ht₁ k hk).1 (hN' t ht₂ k hk').1
  refine commute_of_blocks hAB
    (G := {Δ | ↑Δ.support ⊆ nearBits (C.push t) ∧ ∀ flux, (totalParity flux).2 Δ = 0})
    (G' := {Δ | ↑Δ.support ⊆ nearBits (C'.push t) ∧ ∀ flux, (totalParity flux).2 Δ = 0})
    (fun _ hΔ => hΔ.1) (fun _ hΔ => hΔ.1) (fun _ _ => support_and_parity hy houty)
    (fun _ _ => support_and_parity hz houtz) fun Δ hΔ Δ' hΔ' => ?_
  refine ⟨bitProduct P Δ', bitProduct Q Δ, ?_, hfst P hP1 Δ', ?_, hfst Q hQ1 Δ, ?_⟩
  · exact hcomm y P Δ' fun k hk => (hPk k (hΔ'.1 hk)).commute hCG' hy
      (houty.of_push (hN0.trans ht₁))
  · exact hcomm z Q Δ fun k hk => (hQk k (hΔ.1 hk)).commute hC'G hz
      (houtz.of_push (hN0.trans ht₁))
  · rw [show (bitProduct P Δ').2 Δ + (bitProduct Q Δ).2 Δ' =
      pairing (bitProduct P Δ') (bitProduct Q Δ) by rw [pairing, hfst P hP1, hfst Q hQ1]]
    set α := arcParity G' G with hα
    have hk : ∀ k ∈ Δ'.support, ∀ k' ∈ Δ.support, pairing (P k) (Q k') =
        α * ((totalParity false).2 (Finsupp.single k 1) *
            (totalParity true).2 (Finsupp.single k' 1)) +
          (1 + α) * ((totalParity true).2 (Finsupp.single k 1) *
            (totalParity false).2 (Finsupp.single k' 1)) := fun k hk k' hk' => by
      rw [(hPk k (hΔ'.1 hk)).pairing_eq hGG'.symm (hQk k' (hΔ.1 hk')), hP1, hQ1]
    have hinner : ∀ k ∈ Δ'.support, pairing (P k) (bitProduct Q Δ) = 0 := by
      intro k hkm
      have e : pairing (P k) (bitProduct Q Δ) = α * ((totalParity false).2 (Finsupp.single k 1) *
            (totalParity true).2 Δ) + (1 + α) * ((totalParity true).2 (Finsupp.single k 1) *
            (totalParity false).2 Δ) := by
        let L : Bits Qubit →ₗ[ZMod 2] ZMod 2 :=
          (P k).2.comp ((LinearMap.fst _ _ _).comp (bitProduct Q)) +
            (LinearMap.applyₗ (P k).1).comp ((LinearMap.snd _ _ _).comp (bitProduct Q))
        let R : Bits Qubit →ₗ[ZMod 2] ZMod 2 :=
          (α * (totalParity false).2 (Finsupp.single k 1)) • (totalParity true).2 +
            ((1 + α) * (totalParity true).2 (Finsupp.single k 1)) • (totalParity false).2
        have hLR : L Δ = R Δ := functional_congr fun k' hk' => by
          simp only [L, R, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
            LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.applyₗ_apply_apply, smul_eq_mul,
            bitProduct, Finsupp.linearCombination_single, one_smul, mul_assoc]
          exact hk k hkm k' hk'
        simpa [L, R, pairing, mul_assoc] using hLR
      rw [e, hΔ.2, hΔ.2, mul_zero, mul_zero, mul_zero, mul_zero, add_zero]
    rw [bitProduct, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_induction _ (fun R => pairing R (bitProduct Q Δ) = 0)
      (fun a b ha hb => by rw [pairing_add_left, ha, hb, add_zero])
          (by simp [pairing]) fun k hkm => ?_
    rw [(eq_zero_or_one (Δ' k)).resolve_left (Finsupp.mem_support_iff.1 hkm), one_smul]
    exact hinner k hkm

end Locality

/-- A charge string and a flux string of cones apart anticommute exactly in one of the two
orders of their arcs. -/
theorem pairing_of_apart {E W : Cone south} (h : Apart E W) {a b : Ray} (ha : RayIn E a)
    (hb : RayIn W b) :
    pairing (chargeString false a) (chargeString true b) =
      if E.finish < W.start then 1 else 0 := by
  have := ha.start_lt
  have := ha.lt_finish
  have := hb.start_lt
  have := hb.lt_finish
  have := E.start_lt_finish
  have := W.start_lt_finish
  rw [pairing_chargeString a b (fun p h₁ h₂ => h.not_inCone (ha.inCone p h₁) (hb.inCone p h₂))]
  · rcases h.2 with h' | h'
    · rw [if_neg (by linarith), if_neg (by linarith)]
    · rw [if_pos (by linarith), if_pos h']
  · rcases h.2 with h' | h' <;> intro e <;> linarith

/-- **The exchange of a charge and a flux.** It is the sign of crossing the two given rays,
times minus one for one of the two orientations. -/
theorem isExchange_stringSector (ccw flux : Bool) {E W : Cone south} {a b : Ray}
    (ha : RayIn E a) (hb : RayIn W b) :
    IsExchange isQuasiLocal_toric toricRep ccw (stringSector flux ha) (stringSector (!flux) hb)
      (signOf (pairing (chargeString flux a) (chargeString (!flux) b) +
        if ccw = flux then 1 else 0) • 1) := by
  refine ⟨isSector_stringSector flux ha, isSector_stringSector (!flux) hb, fun C C' hafter => ?_⟩
  have hap : Apart C C' := by
    cases ccw
    · exact ⟨hafter.1, Or.inr hafter.2⟩
    · exact ⟨hafter.1, Or.inl hafter.2⟩
  obtain ⟨N, hN0, hN⟩ := exists_commute_of_apart hap
  refine ⟨N, fun t ht u v hu hv => ?_⟩
  have ht0 : 0 ≤ t := hN0.trans ht
  obtain ⟨c, hc⟩ := exists_rayIn_any (C.push t)
  obtain ⟨d, hd⟩ := exists_rayIn_any (C'.push t)
  set u₀ := stringTransporter flux ha hc with hu₀
  set v₀ := stringTransporter (!flux) hb hd with hv₀
  have hy := commutesOutside_of_transporters hu (isTransporter_stringTransporter flux ha hc)
  have hz := commutesOutside_of_transporters hv (isTransporter_stringTransporter (!flux) hb hd)
  rw [← hu₀] at hy
  rw [← hv₀] at hz
  set y := ((u * star u₀ : toricAux) : ToricSpace →L[ℂ] ToricSpace) with hydef
  set z := ((v * star v₀ : toricAux) : ToricSpace →L[ℂ] ToricSpace) with hzdef
  have hyu : y ∈ unitary (ToricSpace →L[ℂ] ToricSpace) := by
    have h := mul_mem hu.1 (Unitary.star_mem (stringTransporter_mem_unitary flux ha hc))
    exact Unitary.mem_iff.2 ⟨congrArg Subtype.val (Unitary.star_mul_self_of_mem h),
      congrArg Subtype.val (Unitary.mul_star_self_of_mem h)⟩
  have hzu : z ∈ unitary (ToricSpace →L[ℂ] ToricSpace) := by
    have h := mul_mem hv.1 (Unitary.star_mem (stringTransporter_mem_unitary (!flux) hb hd))
    exact Unitary.mem_iff.2 ⟨congrArg Subtype.val (Unitary.star_mul_self_of_mem h),
      congrArg Subtype.val (Unitary.mul_star_self_of_mem h)⟩
  set A := stringOp flux a with hA
  set B := stringOp (!flux) b with hB
  set P := stringOp flux c with hP
  set Q := stringOp (!flux) d with hQ
  have hu' : (u : ToricSpace →L[ℂ] ToricSpace) = y * (P * A) := by
    have e : u = u * star u₀ * u₀ := by
      rw [mul_assoc, Unitary.star_mul_self_of_mem (stringTransporter_mem_unitary flux ha hc),
        mul_one]
    conv_lhs => rw [e]
    rfl
  have hv' : (v : ToricSpace →L[ℂ] ToricSpace) = z * (Q * B) := by
    have e : v = v * star v₀ * v₀ := by
      rw [mul_assoc, Unitary.star_mul_self_of_mem (stringTransporter_mem_unitary (!flux) hb hd),
        mul_one]
    conv_lhs => rw [e]
    rfl
  have hQy : Commute Q y :=
    commute_string_of_apart hap (u * star u₀).2 (hy.of_push ht0) (!flux) (hd.of_push ht0)
  have hPz : Commute P z :=
    commute_string_of_apart hap.symm (v * star v₀).2 (hz.of_push ht0) flux (hc.of_push ht0)
  have hyz : Commute y z := hN t ht y z (u * star u₀).2 (v * star v₀).2 hy hz
  have hpair : pairing (chargeString flux c) (chargeString (!flux) d) =
      if ccw = flux then 1 else 0 := by
    have hc' := hc.of_push ht0
    have hd' := hd.of_push ht0
    have := C.start_lt_finish
    have := C'.start_lt_finish
    cases flux
    · rw [show (!false) = true from rfl, pairing_of_apart hap hc' hd']
      cases ccw
      · rw [if_pos (show C.finish < C'.start by simpa using hafter.2), if_pos rfl]
      · have := hafter.2
        simp only [if_true] at this
        rw [if_neg (by linarith), if_neg (by decide)]
    · rw [show (!true) = false from rfl, pairing_comm, pairing_of_apart hap.symm hd' hc']
      cases ccw
      · have := hafter.2
        simp only [Bool.false_eq_true, if_false] at this
        rw [if_neg (by linarith), if_neg (by decide)]
      · rw [if_pos (show C'.finish < C.start by simpa using hafter.2), if_pos rfl]
  have hAA : ∀ x, A * (A * x) = x := fun x => by
    rw [← mul_assoc, hA, stringOp_mul_self, one_mul]
  have hBB : ∀ x, B * (B * x) = x := fun x => by
    rw [← mul_assoc, hB, stringOp_mul_self, one_mul]
  have hmid : ∀ X, star y * (Q * (star z * (y * (P * (z * X))))) = Q * (P * X) := fun X => by
    rw [← mul_assoc P z X, hPz.eq, mul_assoc z P X, ← mul_assoc y z, hyz.eq, mul_assoc z y,
      ← mul_assoc (star z) z, Unitary.star_mul_self_of_mem hzu, one_mul, ← mul_assoc Q y, hQy.eq,
      mul_assoc y Q, ← mul_assoc (star y) y, Unitary.star_mul_self_of_mem hyu, one_mul]
  have hcross : ∀ (r r' : Ray) (X : ToricSpace →L[ℂ] ToricSpace),
      stringOp flux r * (stringOp (!flux) r' * (stringOp flux r * (stringOp (!flux) r' * X))) =
        signOf (pairing (chargeString flux r) (chargeString (!flux) r')) • X := by
    intro r r' X
    rw [← mul_assoc (stringOp flux r) (stringOp (!flux) r'), stringOp, stringOp,
      shift_mul_comm, ← stringOp, ← stringOp, smul_mul_assoc, mul_assoc,
      ← mul_assoc (stringOp flux r) (stringOp flux r), stringOp_mul_self, one_mul,
      ← mul_assoc, stringOp_mul_self, one_mul]
  apply Subtype.ext
  change signOf (pairing (chargeString flux a) (chargeString (!flux) b) +
      if ccw = flux then 1 else 0) • (1 : ToricSpace →L[ℂ] ToricSpace) =
    star (stringSector (!flux) hb u : ToricSpace →L[ℂ] ToricSpace) *
      star (v : ToricSpace →L[ℂ] ToricSpace) * u *
        (stringSector flux ha v : ToricSpace →L[ℂ] ToricSpace)
  rw [stringSector_apply, stringSector_apply, hu', hv', ← hA, ← hB]
  simp only [star_mul, hA, hB, hP, hQ, star_stringOp]
  simp only [← hA, ← hB, ← hP, ← hQ, mul_assoc, hAA, hBB]
  rw [hmid, hP, hQ, hcross c d, mul_smul_comm, mul_smul_comm, hpair]
  have hBABA : B * (A * (B * A)) =
      signOf (pairing (chargeString flux a) (chargeString (!flux) b)) • 1 := by
    have h1 := hcross a b 1
    rw [mul_one, ← hA, ← hB] at h1
    calc B * (A * (B * A)) = B * (A * (B * (A * (B * B)))) := by
          rw [show B * B = 1 from stringOp_mul_self _ _, mul_one]
      _ = B * (signOf (pairing (chargeString flux a) (chargeString (!flux) b)) • B) := by
          have h2 := hcross a b B
          rw [← hA, ← hB] at h2
          rw [h2]
      _ = _ := by rw [mul_smul_comm, show B * B = 1 from stringOp_mul_self _ _]
  rw [hBABA, smul_smul, ← signOf_add, add_comm]

/-- **A charged exchange.** For some quasi-local algebra over the semion sites and some
representation there are two charged sectors with exchange `-1` for one orientation and `1` for
the other, moved into two cones apart by transporters that commute with the sectors and with each
other. -/
theorem exists_charged_exchange :
    ∃ (A : Type) (_ : CStarAlgebra A)
      (ι : ∀ X : Finset Site, VolumeOp (localDim FusionTheory.semion) X →⋆ₐ[ℂ] A)
      (hι : IsQuasiLocalAlgebra (localDim FusionTheory.semion) ι) (H : Type)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
      (ρ σ : auxiliaryAlgebra hι π (-(Real.pi / 2)) →⋆ₐ[ℂ]
        auxiliaryAlgebra hι π (-(Real.pi / 2))),
      IsSector hι π ρ ∧ IsSector hι π σ ∧
      (∀ t, IsIntertwiner hι π (StarAlgHom.id ℂ _) ρ t → t = 0) ∧
      (∀ t, IsIntertwiner hι π (StarAlgHom.id ℂ _) σ t → t = 0) ∧
      ρ.comp ρ = StarAlgHom.id ℂ _ ∧ σ.comp σ = StarAlgHom.id ℂ _ ∧
      (∃ E W : Cone (-(Real.pi / 2)), E.apex = W.apex ∧ E.finish < W.start ∧
        IsTransporter hι π ρ E 1 ∧ IsTransporter hι π σ W 1 ∧
        ∀ t : ℝ, 0 ≤ t → ∃ u v, IsTransporter hι π ρ (E.push t) u ∧
          IsTransporter hι π σ (W.push t) v ∧ σ u = u ∧ ρ v = v ∧ u * v = v * u) ∧
      IsExchange hι π true ρ σ (-1) ∧ IsExchange hι π false ρ σ 1 ∧
      IsExchange hι π true σ ρ 1 ∧
      (-1 : auxiliaryAlgebra hι π (-(Real.pi / 2))) ≠ 1 := by
  have hπ := Real.pi_pos
  let E : Cone south := ⟨(0, 0), 0, Real.pi / 4, by simp only [south]; linarith, by linarith,
    by simp only [south]; linarith⟩
  let W : Cone south := ⟨(0, 0), 3 * Real.pi / 4, Real.pi, by simp only [south]; linarith,
    by linarith, by simp only [south]; linarith⟩
  have hEW : E.finish < W.start := show Real.pi / 4 < 3 * Real.pi / 4 by linarith
  have hap : Apart E W := ⟨rfl, Or.inr hEW⟩
  obtain ⟨a, ha⟩ := exists_rayIn_any E
  obtain ⟨b, hb⟩ := exists_rayIn_any W
  have hanti : ∀ {r r' : Ray}, RayIn E r → RayIn W r' →
      stringOp false r * stringOp true r' = -(stringOp true r' * stringOp false r) := by
    intro r r' hr hr'
    rw [stringOp, stringOp, shift_mul_comm, pairing_of_apart hap hr hr', if_pos hEW, signOf_one,
      neg_one_smul]
  have hab : pairing (chargeString false a) (chargeString true b) = 1 := by
    rw [pairing_of_apart hap ha hb, if_pos hEW]
  refine ⟨toricAlgebra, inferInstance, toricFamily.embed localDim_semion_eq, isQuasiLocal_toric,
    ToricSpace, inferInstance, inferInstance, inferInstance, toricRep, stringSector false ha,
    stringSector true hb, isSector_stringSector false ha, isSector_stringSector true hb,
    fun t => intertwiner_id_stringSector_eq_zero false ha,
    fun t => intertwiner_id_stringSector_eq_zero true hb,
    StarAlgHom.ext (stringSector_stringSector false ha),
    StarAlgHom.ext (stringSector_stringSector true hb),
    ⟨E, W, rfl, hEW, isTransporter_one_stringSector false ha,
      isTransporter_one_stringSector true hb, fun t ht => ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := exists_rayIn_any (E.push t)
    obtain ⟨d, hd⟩ := exists_rayIn_any (W.push t)
    have hc' := hc.of_push ht
    have hd' := hd.of_push ht
    refine ⟨_, _, isTransporter_stringTransporter false ha hc,
      isTransporter_stringTransporter true hb hd, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [stringSector_apply]
      change stringOp true b * (stringOp false c * stringOp false a) * stringOp true b =
        stringOp false c * stringOp false a
      rw [mul_assoc, mul_assoc (stringOp false c), hanti ha hb, mul_neg, mul_neg, ← mul_assoc
        (stringOp false c), hanti hc' hb, neg_mul, mul_neg, neg_neg, mul_assoc, ← mul_assoc,
        stringOp_mul_self, one_mul]
    · rw [stringSector_apply]
      change stringOp false a * (stringOp true d * stringOp true b) * stringOp false a =
        stringOp true d * stringOp true b
      rw [← mul_assoc, hanti ha hd', neg_mul, mul_assoc (stringOp true d), hanti ha hb, mul_neg,
        neg_neg, mul_assoc, mul_assoc, stringOp_mul_self, mul_one]
    · change stringOp false c * stringOp false a * (stringOp true d * stringOp true b) =
        stringOp true d * stringOp true b * (stringOp false c * stringOp false a)
      calc stringOp false c * stringOp false a * (stringOp true d * stringOp true b)
          = stringOp false c * (stringOp false a * stringOp true d) * stringOp true b := by
            simp only [mul_assoc]
        _ = -(stringOp false c * stringOp true d * (stringOp false a * stringOp true b)) := by
            rw [hanti ha hd']
            simp only [mul_neg, neg_mul, mul_assoc]
        _ = stringOp false c * stringOp true d * (stringOp true b * stringOp false a) := by
            rw [hanti ha hb, mul_neg, neg_neg]
        _ = -(stringOp true d * (stringOp false c * stringOp true b) * stringOp false a) := by
            rw [hanti hc' hd']
            simp only [neg_mul, mul_assoc]
        _ = stringOp true d * stringOp true b * (stringOp false c * stringOp false a) := by
            rw [hanti hc' hb]
            simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
  · have h := isExchange_stringSector true false ha hb
    rwa [show (!false) = true from rfl, hab, if_neg (by decide), add_zero, signOf_one,
      neg_one_smul] at h
  · have h := isExchange_stringSector false false ha hb
    rwa [show (!false) = true from rfl, hab, if_pos rfl, CharTwo.add_self_eq_zero, signOf_zero,
      one_smul] at h
  · have h := isExchange_stringSector true true hb ha
    rwa [show (!true) = false from rfl, pairing_comm, hab, if_pos rfl, CharTwo.add_self_eq_zero,
      signOf_zero, one_smul] at h
  · intro he
    have := congrArg (fun x : toricAux =>
      (x : ToricSpace →L[ℂ] ToricSpace) (lp.single 2 0 1) 0) he
    norm_num at this

end FurtherTheory.WalkerWangExchange
