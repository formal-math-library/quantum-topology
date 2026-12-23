/-
Lee's complex in colour coordinates: Khovanov homology and the second differential.
-/
import Canon.Khovanov.Homology
import Canon.Khovanov.LeeSpectralSequence
import Canon.Lemmas.Khovanov.ColourCycle.LeeTransport
import Canon.Lemmas.Khovanov.DeformedFirstPage
import Canon.Lemmas.Khovanov.Rasmussen

/-!
# Khovanov homology from chains in colour coordinates

In the colour coordinates of `ColourCycle.Points` the chains of Lee's complex of homological
degree `h` and `q`-grading at least `p` are `colourFil Q o h p`, and Lee's differential is the
local map `colourDiff Q`.

* `KhovanovB.ColourCycle.subsingleton_homology`: no new cycles in degree `p` mean no homology.
* `KhovanovB.ColourCycle.nontrivial_homology`: a new cycle in degree `p` means homology.
* `KhovanovB.ColourCycle.leePageDifferential_two_ne_zero`: a chain whose boundary starts eight
  degrees higher means a nonzero second Lee differential.
-/

noncomputable section

namespace KhovanovB

namespace ColourCycle

open Equiv Diagram Finset

variable {D : PD} {α : Type*} [Fintype α] [DecidableEq α] (Q : Points D α) (o : D.Orientation)

/-- The chains of homological degree `h` and `q`-grading at least `p` in colour coordinates. -/
def colourFil (h p : ℤ) : Submodule ℂ (D.State → (α → Bool) → ℂ) :=
  ⨅ s : D.State, (if ((univ.filter fun c => s c = true).card : ℤ) -
      ((univ.filter fun c => D.sign o c = -1).card : ℤ) = h then
    Fil (Q.perm s) (p - ((univ.filter fun c => s c = true).card : ℤ) -
      ((univ.filter fun c => D.sign o c = 1).card : ℤ) +
      2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ))
    else ⊥).comap (LinearMap.proj s)

/-- Lee's differential in colour coordinates. -/
def colourDiff : (D.State → (α → Bool) → ℂ) →ₗ[ℂ] (D.State → (α → Bool) → ℂ) where
  toFun u s κ := ∑ c : D.Crossing, (if s c = true then
    (edgeSign (Function.update s c false) c : ℂ) * flip (Q.a c) (Q.b c) κ *
      u (Function.update s c false) κ else 0)
  map_add' u v := by
    funext s κ
    simp only [Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  map_smul' r u := by
    funext s κ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> ring

variable {Q o}

/-- The chains of `colourFil`, state by state. -/
theorem mem_colourFil {h p : ℤ} {u : D.State → (α → Bool) → ℂ} :
    u ∈ colourFil Q o h p ↔ ∀ s,
      (((univ.filter fun c => s c = true).card : ℤ) -
          ((univ.filter fun c => D.sign o c = -1).card : ℤ) = h →
        u s ∈ Fil (Q.perm s) (p - ((univ.filter fun c => s c = true).card : ℤ) -
          ((univ.filter fun c => D.sign o c = 1).card : ℤ) +
          2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ))) ∧
      (((univ.filter fun c => s c = true).card : ℤ) -
          ((univ.filter fun c => D.sign o c = -1).card : ℤ) ≠ h → u s = 0) := by
  simp only [colourFil, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.proj_apply]
  refine forall_congr' fun s => ?_
  split_ifs with hs
  · exact ⟨fun hu => ⟨fun _ => hu, fun hne => absurd hs hne⟩, fun hu => hu.1 hs⟩
  · rw [Submodule.mem_bot]
    exact ⟨fun hu => ⟨fun he => absurd he hs, fun _ => hu⟩, fun hu => hu.2 hs⟩

omit [Fintype α] [DecidableEq α] in
/-- The differential in colour coordinates, entry by entry. -/
theorem colourDiff_apply (u : D.State → (α → Bool) → ℂ) (s : D.State) (κ : α → Bool) :
    colourDiff Q u s κ = ∑ c : D.Crossing, (if s c = true then
      (edgeSign (Function.update s c false) c : ℂ) * flip (Q.a c) (Q.b c) κ *
        u (Function.update s c false) κ else 0) :=
  rfl

variable (o) in
/-- An enhanced state of homological degree `h` and `q`-grading at least `p`. -/
def InFil (h p : ℤ) (x : EnhancedState D) : Prop :=
  x.height = h + #{c | D.sign o c = -1} ∧
      p - #{c | D.sign o c = 1} + 2 * #{c | D.sign o c = -1} ≤ x.qDegree

variable (hl : D.loops = 0)
include hl

/-- Colour coordinates of a chain of homological degree `h` and `q`-grading at least `p`. -/
theorem decode_mem_colourFil {h p : ℤ} {f : EnhancedState D → ℂ}
    (hf : ∀ x, f x ≠ 0 → InFil o h p x) : decode Q hl f ∈ colourFil Q o h p := by
  rw [mem_colourFil]
  intro s
  constructor
  · intro _
    refine mem_fil_decode Q hl fun ε hε => ?_
    have := (hf _ hε).2
    simp only [EnhancedState.qDegree, EnhancedState.height] at this
    omega
  · intro hs
    have h0 : ∀ ε, f ⟨s, ε⟩ = 0 := fun ε => by
      by_contra hε
      have := (hf _ hε).1
      simp only [EnhancedState.height] at this
      omega
    funext κ
    simp [decode_apply, h0]

/-- Every chain in colour coordinates comes from a chain of Lee's complex of the same degrees. -/
theorem exists_decode_eq_of_mem_colourFil {h p : ℤ} {u : D.State → (α → Bool) → ℂ}
    (hu : u ∈ colourFil Q o h p) :
    ∃ f : EnhancedState D → ℂ, decode Q hl f = u ∧ ∀ x, f x ≠ 0 → InFil o h p x := by
  classical
  rw [mem_colourFil] at hu
  have key : ∀ s : D.State, ∃ g : EnhancedState D → ℂ, decode Q hl g s = u s ∧
      ∀ x : EnhancedState D, x.state = s → g x ≠ 0 → InFil o h p x := by
    intro s
    by_cases hs : ((univ.filter fun c => s c = true).card : ℤ) - #{c | D.sign o c = -1} = h
    · obtain ⟨g, hg, hgs⟩ := exists_decode_eq Q hl ((hu s).1 hs)
      refine ⟨g, hg, fun x hx hne => ?_⟩
      have := (hgs x hne).2
      subst hx
      simp only [InFil, EnhancedState.qDegree, EnhancedState.height]
      omega
    · exact ⟨0, by rw [(hu s).2 hs, map_zero, Pi.zero_apply], fun x _ hne => absurd rfl hne⟩
  choose g hg hgs using key
  refine ⟨fun x => g x.state x, funext fun s => ?_, fun x hx => hgs _ x rfl hx⟩
  rw [← hg s, decode_apply, decode_apply]

/-- The colour coordinates of Lee's differential. -/
theorem colourDiff_decode (f : EnhancedState D → ℂ) :
    colourDiff Q (decode Q hl f) = decode Q hl (complexLee D f) := by
  funext s κ
  rw [colourDiff_apply, decode_complexLee]

omit [Fintype α] [DecidableEq α] hl in
/-- Lee's differential raises the homological degree and does not lower the `q`-grading. -/
theorem inFil_complexLee {h p : ℤ} {f : EnhancedState D → ℂ}
    (hf : ∀ x, f x ≠ 0 → InFil o h p x) (y : EnhancedState D) (hy : complexLee D f y ≠ 0) :
    InFil o (h + 1) p y := by
  rw [complexLee_apply] at hy
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨h1, h2⟩ := hf x (left_ne_zero_of_mul hx)
  have hne : leeIncidence D x y ≠ 0 := fun h0 => hx (by rw [h0, Int.cast_zero, mul_zero])
  obtain ⟨h3, h4⟩ := degree_of_leeIncidence_ne_zero D.isPlanar hne
  exact ⟨by omega, by omega⟩

/-- The differential squares to zero on chains in colour coordinates. -/
theorem colourDiff_comp_colourDiff {h p : ℤ}
    {u : D.State → (α → Bool) → ℂ} (hu : u ∈ colourFil Q o h p) :
    colourDiff Q (colourDiff Q u) = 0 := by
  obtain ⟨f, rfl, -⟩ := exists_decode_eq_of_mem_colourFil hl hu
  rw [colourDiff_decode hl, colourDiff_decode hl, complexLee_complexLee, map_zero]

/-- Membership in `colourFil` read off the chain. -/
theorem inFil_of_decode_mem_colourFil {h p : ℤ} {f : EnhancedState D → ℂ}
    (hf : decode Q hl f ∈ colourFil Q o h p) (x : EnhancedState D) (hx : f x ≠ 0) :
    InFil o h p x := by
  obtain ⟨g, hg, hgs⟩ := exists_decode_eq_of_mem_colourFil hl hf
  obtain rfl := decode_injective Q hl hg
  exact hgs x hx

omit hl

/-- Into the lowest degree Lee's differential is Khovanov's on the part of that degree. -/
theorem leeIncidence_eq_ite {x y : EnhancedState D} (h : y.qDegree ≤ x.qDegree) :
    leeIncidence D x y = if x.qDegree = y.qDegree then incidence D x y else 0 := by
  split_ifs with hxy
  · exact leeIncidence_eq_incidence D.isPlanar x y (by omega)
  · by_contra hne
    rcases (degree_of_leeIncidence_ne_zero D.isPlanar hne).2 with h2 | h2 <;> omega

/-- The part of degree `b` of a rational chain, mapped by Khovanov's differential, agrees in
degree `b` with Lee's differential of a chain of degree at least `b`. -/
theorem differential_part_eq {b : ℤ} {g : EnhancedState D → ℚ}
    (hg : ∀ x, g x ≠ 0 → b ≤ x.qDegree) (y : EnhancedState D) :
    differential ℚ D (fun x => if x.qDegree = b then g x else 0) y =
      if y.qDegree = b then leeDifferential D g y else 0 := by
  rw [differential_apply, leeDifferential_apply]
  by_cases hy : y.qDegree = b
  · rw [if_pos hy]
    refine sum_congr rfl fun x _ => ?_
    by_cases h0 : g x = 0
    · simp [h0]
    have := hg x h0
    rw [leeIncidence_eq_ite (show y.qDegree ≤ x.qDegree by omega), hy]
    by_cases hx : x.qDegree = b <;> simp [hx]
  · rw [if_neg hy]
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : x.qDegree = b
    · have h0 : incidence D x y = 0 := by
        by_contra hne
        have := (incidence_ne_zero D.isPlanar hne).2
        omega
      simp [h0]
    · simp [hx]

/-- A chain of `qFiltrationDegree` is one supported in `InFil`. -/
theorem mem_qFiltrationDegree_iff_inFil {h p : ℤ} {f : EnhancedState D → ℚ} :
    f ∈ qFiltrationDegree D o h p ↔ ∀ x, f x ≠ 0 → InFil o h p x := by
  rw [qFiltrationDegree, Submodule.mem_inf, mem_qFiltration_iff,
    mem_homologicalGrading_iff_forall]
  unfold InFil EnhancedState.homologicalDegree EnhancedState.height
  refine ⟨fun hh x hx => ?_, fun hh => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · have := hh.1 x hx
    have := hh.2 x hx
    omega
  · have := hh x hx
    omega
  · have := hh x hx
    omega

include hl

/-- **Without new cycles in degree `p` there is no Khovanov homology.** -/
theorem subsingleton_homology (h p : ℤ)
    (H : ∀ z ∈ colourFil Q o h p, colourDiff Q z ∈ colourFil Q o (h + 1) (p + 1) →
      ∃ b ∈ colourFil Q o (h - 1) p, z - colourDiff Q b ∈ colourFil Q o h (p + 1)) :
    Subsingleton (homology ℚ D o h p) := by
  unfold homology bracketHomology
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  rintro ⟨z, hz⟩ -
  obtain ⟨hdz, hzp⟩ := Submodule.mem_inf.1 hz
  rw [LinearMap.mem_ker] at hdz
  have hzp' : ∀ x, z x ≠ 0 →
      x.height = h + #{c | D.sign o c = -1} ∧
      x.qDegree = p - #{c | D.sign o c = 1} + 2 * #{c | D.sign o c = -1} := hzp
  show z ∈ (bracketPiece ℚ D _ _).map (differential ℚ D)
  -- the chain with complex coefficients is a cycle in degree `p`
  have hzc : ∀ x, (z x : ℂ) ≠ 0 → InFil o h p x := fun x hx => by
    obtain ⟨h1, h2⟩ := hzp' x (fun h0 => hx (by rw [h0, Rat.cast_zero]))
    exact ⟨h1, by omega⟩
  have hzb : ∀ x, z x ≠ 0 → p - #{c | D.sign o c = 1} + 2 * #{c | D.sign o c = -1} ≤ x.qDegree :=
      fun x hx => by
    have := (hzp' x hx).2
    omega
  have hzpart : (fun x =>
      if x.qDegree = p - #{c | D.sign o c = 1} + 2 * #{c | D.sign o c = -1}
      then z x else 0) = z :=
      funext fun x => by
    by_cases h0 : z x = 0
    · simp [h0]
    · exact if_pos (hzp' x h0).2
  obtain ⟨b, hb, hzb'⟩ := H _ (decode_mem_colourFil hl hzc) (by
    rw [colourDiff_decode hl]
    refine decode_mem_colourFil hl fun y hy => ?_
    obtain ⟨h1, h2⟩ := inFil_complexLee hzc y hy
    refine ⟨h1, ?_⟩
    by_contra hlt
    have hq : y.qDegree = p - #{c | D.sign o c = 1} + 2 * #{c | D.sign o c = -1} := by omega
    have e := differential_part_eq hzb y
    rw [hzpart, hdz, if_pos hq, Pi.zero_apply] at e
    exact hy (by rw [complexLee_cast]; simp [← e]))
  obtain ⟨bc, rfl, hbc⟩ := exists_decode_eq_of_mem_colourFil hl hb
  rw [colourDiff_decode hl, ← map_sub] at hzb'
  obtain ⟨φ, hφ⟩ := exists_functional_one
  have hφq : ∀ q : ℚ, φ (q : ℂ) = q := fun q => by
    rw [← mul_one (q : ℂ), ← Rat.smul_def, map_smul, hφ, smul_eq_mul, mul_one]
  have hg : ∀ x, φ (bc x) ≠ 0 → p - #{c | D.sign o c = 1}
      + 2 * #{c | D.sign o c = -1} ≤ x.qDegree :=
      fun x hx =>
    (hbc x fun h0 => hx (by rw [h0, map_zero])).2
  refine ⟨fun x => if x.qDegree = p - #{c | D.sign o c = 1} + 2 * #{c | D.sign o c = -1}
      then φ (bc x) else 0, fun x hx => ?_,
    funext fun y => ?_⟩
  · simp only [ne_eq, ite_eq_right_iff, not_forall] at hx
    obtain ⟨hq, hne⟩ := hx
    have := (hbc x fun h0 => hne (by rw [h0, map_zero])).1
    show x.height = h + #{c | D.sign o c = -1} - 1 ∧
        x.qDegree = p - #{c | D.sign o c = 1} + 2 * #{c | D.sign o c = -1}
    exact ⟨by omega, hq⟩
  · rw [differential_part_eq hg y]
    split_ifs with hy
    · have e : (z y : ℂ) - complexLee D bc y = 0 := by
        by_contra hne
        have := (inFil_of_decode_mem_colourFil hl hzb' y hne).2
        omega
      have e' := congrFun (map_complexLee φ bc) y
      rw [← e', ← sub_eq_zero.1 e, hφq]
    · by_contra hne
      exact hy (hzp' y (Ne.symm hne)).2

/-- **A new cycle in degree `p` gives Khovanov homology.** -/
theorem nontrivial_homology {h p : ℤ} {z : D.State → (α → Bool) → ℂ}
    (hz : z ∈ colourFil Q o h p) (hdz : colourDiff Q z ∈ colourFil Q o (h + 1) (p + 1))
    (H : ∀ b ∈ colourFil Q o (h - 1) p, z - colourDiff Q b ∉ colourFil Q o h (p + 1)) :
    Nontrivial (homology ℚ D o h p) := by
  classical
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  unfold homology bracketHomology at hn
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff] at hn
  obtain ⟨f, rfl, hf⟩ := exists_decode_eq_of_mem_colourFil hl hz
  rw [colourDiff_decode hl] at hdz
  let B := Module.Free.chooseBasis ℚ ℂ
  let φ : Module.Free.ChooseBasisIndex ℚ ℂ → ℂ →ₗ[ℚ] ℚ :=
    fun i => Finsupp.lapply i ∘ₗ B.repr.toLinearMap
  let g : Module.Free.ChooseBasisIndex ℚ ℂ → EnhancedState D → ℚ :=
    fun i x => if x.qDegree = p - #{c | D.sign o c = 1} + 2 * #{c | D.sign o c = -1}
        then φ i (f x) else 0
  have hgf : ∀ i x, φ i (f x) ≠ 0 → InFil o h p x := fun i x hx =>
    hf x fun h0 => hx (by rw [h0, map_zero])
  have key : ∀ i, ∃ b ∈ bracketPiece ℚ D (h + #{c | D.sign o c = -1} - 1)
      (p - #{c | D.sign o c = 1} + 2 * #{c | D.sign o c = -1}),
      differential ℚ D b = g i := by
    intro i
    have hd : differential ℚ D (g i) = 0 := funext fun y => by
      rw [differential_part_eq (fun x hx => (hgf i x hx).2) y, Pi.zero_apply]
      split_ifs with hy
      · rw [← congrFun (map_complexLee (φ i) f) y]
        have e : complexLee D f y = 0 := by
          by_contra hne
          have := (inFil_of_decode_mem_colourFil hl hdz y hne).2
          omega
        rw [e, map_zero]
      · rfl
    have hp : g i ∈ bracketPiece ℚ D (h + #{c | D.sign o c = -1})
        (p - #{c | D.sign o c = 1} + 2 * #{c | D.sign o c = -1}) := fun x hx => by
      simp only [g, ne_eq, ite_eq_right_iff, not_forall] at hx
      obtain ⟨hq, hne⟩ := hx
      exact ⟨(hgf i x hne).1, hq⟩
    exact hn (x := ⟨g i, Submodule.mem_inf.2 ⟨hd, hp⟩⟩) trivial
  choose a ha hag using key
  obtain ⟨t, ht⟩ := exists_eq_sum_repr B f
  let b : EnhancedState D → ℂ := fun x => ∑ i ∈ t, B i * (a i x : ℂ)
  have hb : ∀ x, b x ≠ 0 → InFil o (h - 1) p x := fun x hx => by
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨h1, h2⟩ := ha i x fun h0 => hi (by rw [h0, Rat.cast_zero, mul_zero])
    exact ⟨by omega, by omega⟩
  refine H _ (decode_mem_colourFil hl hb) ?_
  rw [colourDiff_decode hl, ← map_sub]
  refine decode_mem_colourFil hl fun y hy => ?_
  have h1 : InFil o h p y := by
    by_contra hne
    refine hy ?_
    rw [Pi.sub_apply, not_not.1 (mt (hf y) hne), zero_sub, neg_eq_zero]
    by_contra hd
    exact hne (by simpa using inFil_complexLee hb y hd)
  refine ⟨h1.1, ?_⟩
  by_contra hlt
  have hq : y.qDegree = p - #{c | D.sign o c = 1} + 2 * #{c | D.sign o c = -1} := by
    have := h1.2
    omega
  refine hy ?_
  have e : ∀ i, leeDifferential D (a i) y = φ i (f y) := fun i => by
    have e1 := differential_part_eq (fun x hx => le_of_eq (ha i x hx).2.symm) y
    rw [show (fun x => if x.qDegree = p - #{c | D.sign o c = 1} + 2 * #{c | D.sign o c = -1}
        then a i x else 0) = a i from
      funext fun x => by
        by_cases h0 : a i x = 0
        · simp [h0]
        · exact if_pos (ha i x h0).2, hag i, if_pos hq] at e1
    rw [← e1]
    exact if_pos hq
  rw [Pi.sub_apply, complexLee_sum, sum_congr rfl fun i _ => by rw [e i], sub_eq_zero]
  exact (ht y).symm

/-- **A chain whose boundary starts eight degrees higher gives a nonzero second differential of
Lee's spectral sequence.** -/
theorem leePageDifferential_two_ne_zero {h p : ℤ} {z : D.State → (α → Bool) → ℂ}
    (hz : z ∈ colourFil Q o h p) (hdz : colourDiff Q z ∈ colourFil Q o (h + 1) (p + 8))
    (H : ∀ b ∈ colourFil Q o h (p + 1),
      colourDiff Q z - colourDiff Q b ∉ colourFil Q o (h + 1) (p + 9)) :
    leePageDifferential D o 2 h p ≠ 0 := by
  classical
  intro hzero
  obtain ⟨f, rfl, hf⟩ := exists_decode_eq_of_mem_colourFil hl hz
  rw [colourDiff_decode hl] at hdz
  let B := Module.Free.chooseBasis ℚ ℂ
  let φ : Module.Free.ChooseBasisIndex ℚ ℂ → ℂ →ₗ[ℚ] ℚ :=
    fun i => Finsupp.lapply i ∘ₗ B.repr.toLinearMap
  have key : ∀ i, ∃ a u : EnhancedState D → ℚ, a ∈ qFiltrationDegree D o h (p + 1) ∧
      u ∈ qFiltrationDegree D o (h + 1) (p + 9) ∧
      u + leeDifferential D a = leeDifferential D fun x => φ i (f x) := by
    intro i
    let g : EnhancedState D → ℚ := fun x => φ i (f x)
    have hg : g ∈ FilteredComplex.cycles (leeDifferential D) (qFiltrationDegree D o h)
        (qFiltrationDegree D o (h + 1)) (4 * ((2 : ℕ) : ℤ)) p := by
      refine ⟨mem_qFiltrationDegree_iff_inFil.2 fun x hx => hf x fun h0 => hx ?_, ?_⟩
      · simp [g, h0]
      · refine mem_qFiltrationDegree_iff_inFil.2 fun y hy => ?_
        rw [show leeDifferential D g = _ from (map_complexLee (φ i) f).symm] at hy
        have := inFil_of_decode_mem_colourFil hl hdz y fun h0 => hy (by simp [h0])
        simpa using this
    have e := LinearMap.congr_fun hzero (Submodule.Quotient.mk ⟨g, hg⟩)
    have e' := (Submodule.Quotient.mk_eq_zero _).1 e
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 e'
    obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hv
    refine ⟨a, u, ?_, ?_, huv⟩
    · simpa using ha
    · simpa [add_assoc] using hu.1
  choose a u ha hu hau using key
  obtain ⟨t, ht⟩ := exists_eq_sum_repr B f
  let b : EnhancedState D → ℂ := fun x => ∑ i ∈ t, B i * (a i x : ℂ)
  have hb : ∀ x, b x ≠ 0 → InFil o h (p + 1) x := fun x hx => by
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hx
    exact mem_qFiltrationDegree_iff_inFil.1 (ha i) x fun h0 =>
      hi (by rw [h0, Rat.cast_zero, mul_zero])
  refine H _ (decode_mem_colourFil hl hb) ?_
  rw [colourDiff_decode hl, colourDiff_decode hl, ← map_sub]
  refine decode_mem_colourFil hl fun y hy => ?_
  have e : complexLee D f y - complexLee D b y = ∑ i ∈ t, B i * (u i y : ℂ) := by
    conv_lhs => rw [show f = fun x => ∑ i ∈ t, B i * (φ i (f x) : ℂ) from
      funext fun x => (ht x).symm]
    rw [complexLee_sum, complexLee_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← Rat.cast_sub, ← hau i, Pi.add_apply, add_sub_cancel_right]
  rw [Pi.sub_apply, e] at hy
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hy
  exact mem_qFiltrationDegree_iff_inFil.1 (hu i) y fun h0 =>
    hi (by rw [h0, Rat.cast_zero, mul_zero])

end ColourCycle

end KhovanovB

end
