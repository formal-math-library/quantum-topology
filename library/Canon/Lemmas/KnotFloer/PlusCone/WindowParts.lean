/-
The components of the chains of a window of a surgery cone and the dimensions they give.
-/
import Canon.Lemmas.KnotFloer.PlusCone.ChainCounts
import Canon.Lemmas.KnotFloer.PlusCone.ConeParts
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConePlus

/-!
# The components of a window

A chain of the window of a cone, for the labels `[M, N)` of the `A⁺` and `[M + step, N)` of the
`B⁺`, is the family of its components.  The differential in those of the `A⁺` is that of `A⁺`,
in those of the `B⁺` it adds the images of `v` and `h` that stay in the window.  So a space of
chains of one degree that is closed under the inclusions and projects onto given spaces has the
sum of their dimensions.

## Main results

* `KnotFloer.PlusCone.winA_differential`, `winB_differential`: the differential by components.
* `KnotFloer.PlusCone.finrank_of_parts`: dimensions by components.
-/

noncomputable section

open Finsupp Module FloerAnalysis.ConeTails

namespace KnotFloer.PlusCone

open SurgeryFormula

variable {G : Type*} {C : KnotComplex G} (hC : HasFlipEquivalence C) {s : ℤ → ℤ} {step M N : ℤ}

/-- The chains of the window. -/
abbrev WinChain (C : KnotComplex G) (s : ℤ → ℤ) (step M N : ℤ) : Type _ :=
  window C s step M N →₀ ZMod 2

/-- The component in a copy of `A⁺` of a chain of the window. -/
def winA (n : ℤ) : WinChain C s step M N →ₗ[ZMod 2] (aComplex C (s n)).Chain :=
  readA C s n ∘ₗ windowExtend _

/-- The component in a copy of `B⁺` of a chain of the window. -/
def winB (n : ℤ) : WinChain C s step M N →ₗ[ZMod 2] (bComplex C).Chain :=
  readB C s n ∘ₗ windowExtend _

/-- The inclusion of a copy of `A⁺` in the chains of the window. -/
def winInclA (n : ℤ) : (aComplex C (s n)).Chain →ₗ[ZMod 2] WinChain C s step M N :=
  windowRestrict _ ∘ₗ coneInclA C s n

/-- The inclusion of a copy of `B⁺` in the chains of the window. -/
def winInclB (n : ℤ) : (bComplex C).Chain →ₗ[ZMod 2] WinChain C s step M N :=
  windowRestrict _ ∘ₗ coneInclB C s n

/-- Truncation to the window keeps the component of a copy of `A⁺` inside. -/
theorem readA_truncate {n : ℤ} (hn : n ∈ Finset.Ico M N) (z : ConeBasis C s →₀ ZMod 2) :
    readA C s n (windowExtend _ (windowRestrict (window C s step M N) z)) = readA C s n z :=
  Finsupp.ext fun p => mapDomain_apply Subtype.val_injective _
    (⟨Sum.inl ⟨n, p⟩, Finset.mem_Ico.1 hn⟩ : window C s step M N)

/-- Truncation to the window keeps the component of a copy of `B⁺` inside. -/
theorem readB_truncate {n : ℤ} (hn : n ∈ Finset.Ico (M + step) N)
    (z : ConeBasis C s →₀ ZMod 2) :
    readB C s n (windowExtend _ (windowRestrict (window C s step M N) z)) = readB C s n z :=
  Finsupp.ext fun p => mapDomain_apply Subtype.val_injective _
    (⟨Sum.inr (n, p), Finset.mem_Ico.1 hn⟩ : window C s step M N)

/-- A chain of the window has no component in a copy of `A⁺` outside. -/
theorem winA_eq_zero {n : ℤ} (hn : n ∉ Finset.Ico M N) (u : WinChain C s step M N) :
    winA n u = 0 :=
  Finsupp.ext fun _ => windowExtend_apply_of_notMem u fun h =>
    hn (Finset.mem_Ico.2 (show M ≤ n ∧ n < N from h))

/-- A chain of the window is known by its components. -/
theorem win_ext {u w : WinChain C s step M N}
    (hA : ∀ n ∈ Finset.Ico M N, winA n u = winA n w)
    (hB : ∀ n ∈ Finset.Ico (M + step) N, winB n u = winB n w) : u = w := by
  refine Finsupp.ext fun ⟨x, hx⟩ => ?_
  rw [← mapDomain_apply Subtype.val_injective u ⟨x, hx⟩,
    ← mapDomain_apply Subtype.val_injective w ⟨x, hx⟩]
  rcases x with ⟨n, p⟩ | ⟨n, p⟩
  · exact DFunLike.congr_fun (hA n (Finset.mem_Ico.2 hx)) p
  · exact DFunLike.congr_fun (hB n (Finset.mem_Ico.2 hx)) p

/-- The component of an included chain in its copy. -/
theorem winA_winInclA {n : ℤ} (hn : n ∈ Finset.Ico M N) (v : (aComplex C (s n)).Chain) :
    winA n (winInclA (step := step) (M := M) (N := N) n v) = v := by
  show readA C s n (windowExtend _ (windowRestrict _ (coneInclA C s n v))) = v
  rw [readA_truncate hn, readA_inclA]

/-- The component of an included chain in another copy of `A⁺`. -/
theorem winA_winInclA_ne {n m : ℤ} (hm : m ∈ Finset.Ico M N) (h : n ≠ m)
    (v : (aComplex C (s n)).Chain) :
    winA m (winInclA (step := step) (M := M) (N := N) n v) = 0 := by
  show readA C s m (windowExtend _ (windowRestrict _ (coneInclA C s n v))) = 0
  rw [readA_truncate hm, readA_inclA_ne h]

/-- An included chain of `B⁺` has no component in the copies of `A⁺`. -/
theorem winA_winInclB {n m : ℤ} (hm : m ∈ Finset.Ico M N) (v : (bComplex C).Chain) :
    winA m (winInclB (s := s) (step := step) (M := M) (N := N) n v) = 0 := by
  show readA C s m (windowExtend _ (windowRestrict _ (coneInclB C s n v))) = 0
  rw [readA_truncate hm, readA_inclB]

/-- The component of an included chain of `B⁺` in its copy. -/
theorem winB_winInclB {n : ℤ} (hn : n ∈ Finset.Ico (M + step) N) (v : (bComplex C).Chain) :
    winB n (winInclB (s := s) (step := step) (M := M) (N := N) n v) = v := by
  show readB C s n (windowExtend _ (windowRestrict _ (coneInclB C s n v))) = v
  rw [readB_truncate hn, readB_inclB]

/-- The component of an included chain of `B⁺` in another copy. -/
theorem winB_winInclB_ne {n m : ℤ} (hm : m ∈ Finset.Ico (M + step) N) (h : n ≠ m)
    (v : (bComplex C).Chain) :
    winB m (winInclB (s := s) (step := step) (M := M) (N := N) n v) = 0 := by
  show readB C s m (windowExtend _ (windowRestrict _ (coneInclB C s n v))) = 0
  rw [readB_truncate hm, readB_inclB_ne h]

/-- The component of a boundary in a copy of `A⁺`, for any step. -/
theorem readA_coneDifferential (m : ℤ) (z : ConeBasis C s →₀ ZMod 2) :
    readA C s m (coneDifferential C hC s step z) = (aTower C (s m)).d (readA C s m z) := by
  refine LinearMap.congr_fun (f := readA C s m ∘ₗ coneDifferential C hC s step)
    (g := (aTower C (s m)).d ∘ₗ readA C s m) (cone_hom_ext C s (fun n v => ?_) fun n v => ?_) z
  · simp only [LinearMap.comp_apply, coneDifferential_inclA, map_add, readA_inclB, add_zero]
    rcases eq_or_ne n m with rfl | h
    · rw [readA_inclA, readA_inclA]
      rfl
    · rw [readA_inclA_ne h, readA_inclA_ne h, map_zero]
  · simp only [LinearMap.comp_apply, coneDifferential_inclB, readA_inclB]
    exact ((congrArg (aTower C (s m)).d (readA_inclB n m v)).trans (map_zero _)).symm

/-- The component of a boundary in a copy of `B⁺`, for any step. -/
theorem readB_coneDifferential (m : ℤ) (z : ConeBasis C s →₀ ZMod 2) :
    readB C s (m + step) (coneDifferential C hC s step z) =
      (columnTower C).d (readB C s (m + step) z) +
      (verticalMap C (s (m + step))).1 (readA C s (m + step) z) +
      (horizontalMap C (s m) hC).1 (readA C s m z) := by
  refine LinearMap.congr_fun (f := readB C s (m + step) ∘ₗ coneDifferential C hC s step)
    (g := (columnTower C).d ∘ₗ readB C s (m + step) +
      (verticalMap C (s (m + step))).1 ∘ₗ readA C s (m + step) +
      (horizontalMap C (s m) hC).1 ∘ₗ readA C s m) (cone_hom_ext C s (fun n v => ?_) fun n v => ?_) z
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, coneDifferential_inclA, map_add,
      readB_inclA, zero_add]
    rw [show (columnTower C).d (readB C s (m + step) (coneInclA C s n v)) = (0 : (bComplex C).Chain)
      from (congrArg (columnTower C).d (readB_inclA n (m + step) v)).trans (map_zero _), zero_add]
    congr 1
    · rcases eq_or_ne n (m + step) with rfl | h
      · rw [readB_inclB, readA_inclA]
      · rw [readB_inclB_ne h, readA_inclA_ne h, map_zero]
    · rcases eq_or_ne n m with rfl | h
      · rw [readB_inclB, readA_inclA]
      · rw [readB_inclB_ne (by omega), readA_inclA_ne h, map_zero]
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, coneDifferential_inclB, readA_inclB,
      map_zero, add_zero]
    rcases eq_or_ne n (m + step) with rfl | h
    · rw [readB_inclB, readB_inclB]
      rfl
    · rw [readB_inclB_ne h, readB_inclB_ne h, map_zero]

/-- The differential of the window. -/
abbrev winD : Module.End (ZMod 2) (WinChain C s step M N) :=
  windowEnd (coneDifferential C hC s step) _

/-- The component of a boundary of the window in a copy of `A⁺`. -/
theorem winA_differential {n : ℤ} (hn : n ∈ Finset.Ico M N) (u : WinChain C s step M N) :
    winA n (winD hC u) = (aTower C (s n)).d (winA n u) := by
  show readA C s n (windowExtend _ (windowRestrict _ (coneDifferential C hC s step _))) = _
  rw [readA_truncate hn, readA_coneDifferential]
  rfl

/-- The component of a boundary of the window in a copy of `B⁺`. -/
theorem winB_differential {m : ℤ} (hm : m + step ∈ Finset.Ico (M + step) N)
    (u : WinChain C s step M N) :
    winB (m + step) (winD hC u) = (columnTower C).d (winB (m + step) u) +
      (verticalMap C (s (m + step))).1 (winA (m + step) u) +
      (horizontalMap C (s m) hC).1 (winA m u) := by
  show readB C s (m + step)
    (windowExtend _ (windowRestrict _ (coneDifferential C hC s step _))) = _
  rw [readB_truncate hm, readB_coneDifferential]
  rfl

variable {sh : ℤ → ℤ} {k : ℤ}

/-- The grading of the window. -/
abbrev winGrading (C : KnotComplex G) (s : ℤ → ℤ) (step M N : ℤ) (sh : ℤ → ℤ) :
    window C s step M N → ℤ :=
  fun x => shiftGrading C s sh x

/-- The component in a copy of `A⁺` of a chain of the window of one degree. -/
theorem winA_mem_deg {u : WinChain C s step M N}
    (hu : u ∈ gradedChains (winGrading C s step M N sh) k) (n : ℤ) :
    winA n u ∈ (aTower C (s n)).deg (k - sh n) := fun p hp => by
  by_cases hn : n ∈ Finset.Ico M N
  · have h : (aComplex C (s n)).grading p + sh n = k :=
      hu (mem_support_iff.2 ((mapDomain_apply Subtype.val_injective u
        ⟨Sum.inl ⟨n, p⟩, Finset.mem_Ico.1 hn⟩).symm.trans_ne (show winA n u p ≠ 0 from (mem_support_iff (f := winA n u)).1 hp)))
    exact eq_sub_of_add_eq h
  · exact absurd (DFunLike.congr_fun (winA_eq_zero hn u) p)
      ((mem_support_iff (f := winA n u)).1 hp)

/-- The component in a copy of `B⁺` of a chain of the window of one degree. -/
theorem winB_mem_deg {u : WinChain C s step M N}
    (hu : u ∈ gradedChains (winGrading C s step M N sh) k) {n : ℤ}
    (hn : n ∈ Finset.Ico (M + step) N) :
    winB n u ∈ (columnTower C).deg (k + 1 - sh n) := fun p hp => by
  have h : (bComplex C).grading p + sh n - 1 = k :=
    hu (mem_support_iff.2 ((mapDomain_apply Subtype.val_injective u
      ⟨Sum.inr (n, p), Finset.mem_Ico.1 hn⟩).symm.trans_ne
        (show winB n u p ≠ 0 from (mem_support_iff (f := winB n u)).1 hp)))
  show (bComplex C).grading p = k + 1 - sh n
  omega

/-- An included chain of `A⁺` of one degree. -/
theorem winInclA_mem_deg {n j : ℤ} {v : (aComplex C (s n)).Chain}
    (hv : v ∈ (aTower C (s n)).deg j) (h : j + sh n = k) :
    winInclA (step := step) (M := M) (N := N) n v ∈
      gradedChains (winGrading C s step M N sh) k := by
  classical
  intro x hx
  have hx₀ : winInclA (step := step) (M := M) (N := N) n v x ≠ 0 :=
    (mem_support_iff (f := winInclA n v)).1 hx
  have hx' : x.1 ∈ (coneInclA C s n v).support := mem_support_iff.2 hx₀
  obtain ⟨p, hp, hpx⟩ := Finset.mem_image.1 (mapDomain_support hx')
  have : (aComplex C (s n)).grading p = j := hv hp
  show shiftGrading C s sh x.1 = k
  rw [← hpx]
  show (aComplex C (s n)).grading p + sh n = k
  omega

/-- An included chain of `B⁺` of one degree. -/
theorem winInclB_mem_deg {n j : ℤ} {v : (bComplex C).Chain}
    (hv : v ∈ (columnTower C).deg j) (h : j + sh n - 1 = k) :
    winInclB (s := s) (step := step) (M := M) (N := N) n v ∈
      gradedChains (winGrading C s step M N sh) k := by
  classical
  intro x hx
  have hx₀ : winInclB (step := step) (M := M) (N := N) n v x ≠ 0 :=
    (mem_support_iff (f := winInclB n v)).1 hx
  have hx' : x.1 ∈ (coneInclB C s n v).support := mem_support_iff.2 hx₀
  obtain ⟨p, hp, hpx⟩ := Finset.mem_image.1 (mapDomain_support hx')
  have : (bComplex C).grading p = j := hv hp
  show shiftGrading C s sh x.1 = k
  rw [← hpx]
  show (bComplex C).grading p + sh n - 1 = k
  omega

/-- A degree of the window has finitely many basis elements. -/
theorem finite_winGrading (k : ℤ) : {x | winGrading C s step M N sh x = k}.Finite := by
  have : Finite G := C.finite_generator
  let f : window C s step M N → ℤ × (G ⊕ G) := fun x =>
    Sum.elim (fun p => (p.1, Sum.inl p.2.1.1)) (fun p => (p.1, Sum.inr p.2.1.1)) x.1
  refine Set.Finite.of_finite_image (f := f) (((Set.finite_Icc (min M (M + step)) N).prod
    (Set.finite_univ (α := G ⊕ G))).subset ?_) ?_
  · rintro _ ⟨⟨⟨n, p⟩ | ⟨n, p⟩, hb⟩, -, rfl⟩
    · have hb' : M ≤ n ∧ n < N := hb
      exact ⟨(show n ∈ Set.Icc _ _ from ⟨by omega, by omega⟩), Set.mem_univ _⟩
    · have hb' : M + step ≤ n ∧ n < N := hb
      exact ⟨(show n ∈ Set.Icc _ _ from ⟨by omega, by omega⟩), Set.mem_univ _⟩
  · rintro ⟨⟨n, ⟨⟨x, i⟩, hp⟩⟩ | ⟨n, ⟨⟨x, i⟩, hp⟩⟩, hb⟩ h
      ⟨⟨n', ⟨⟨x', i'⟩, hp'⟩⟩ | ⟨n', ⟨⟨x', i'⟩, hp'⟩⟩, hb'⟩ h' hf <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, reduceCtorEq, and_false,
        Sum.inl.injEq, Sum.inr.injEq] at hf
    all_goals
      obtain ⟨rfl, rfl⟩ := hf
      simp only [Set.mem_ofPred_eq, winGrading, shiftGrading, Sum.elim_inl, Sum.elim_inr,
        infinityGrading] at h h'
      obtain rfl : i = i' := by omega
      rfl

/-- **Dimensions by components.**  A space of chains of one degree of the window that contains
the inclusions of the spaces given for the copies of `B⁺`, whose components in the `A⁺` make up
the spaces given there and whose members without such components are given by the spaces of the
`B⁺`, has the sum of their dimensions. -/
theorem finrank_of_parts (T : Submodule (ZMod 2) (WinChain C s step M N))
    [Module.Finite (ZMod 2) T]
    (TA : ∀ n, Submodule (ZMod 2) (aComplex C (s n)).Chain)
    (TB : ℤ → Submodule (ZMod 2) (bComplex C).Chain)
    [∀ n, Module.Finite (ZMod 2) (TA n)] [∀ n, Module.Finite (ZMod 2) (TB n)]
    (hA : ∀ u ∈ T, ∀ n ∈ Finset.Ico M N, winA n u ∈ TA n)
    (hA' : ∀ n ∈ Finset.Ico M N, ∀ t ∈ TA n, ∃ u ∈ T, winA n u = t ∧
      ∀ m ∈ Finset.Ico M N, m ≠ n → winA m u = 0)
    (hB : ∀ u ∈ T, (∀ n ∈ Finset.Ico M N, winA n u = 0) →
      ∀ n ∈ Finset.Ico (M + step) N, winB n u ∈ TB n)
    (hB' : ∀ n ∈ Finset.Ico (M + step) N, ∀ t ∈ TB n, winInclB n t ∈ T) :
    finrank (ZMod 2) T = ∑ n ∈ Finset.Ico M N, finrank (ZMod 2) (TA n) +
      ∑ n ∈ Finset.Ico (M + step) N, finrank (ZMod 2) (TB n) := by
  classical
  let Φ : T →ₗ[ZMod 2] (∀ n : Finset.Ico M N, TA n.1) := LinearMap.pi fun n =>
    LinearMap.codRestrict (TA n.1) (winA n.1 ∘ₗ T.subtype) fun u => hA u.1 u.2 n.1 n.2
  have hsurj : Function.Surjective Φ := fun t => by
    choose u hu hun hum using fun n : Finset.Ico M N => hA' n.1 n.2 (t n).1 (t n).2
    refine ⟨⟨∑ n, u n, sum_mem fun n _ => hu n⟩, funext fun n => Subtype.ext ?_⟩
    show winA n.1 (∑ m, u m) = (t n).1
    rw [map_sum, Finset.sum_eq_single n
      (fun m _ hm => hum m n.1 n.2 fun h => hm (Subtype.ext h).symm) (by simp), hun]
  let Ψ : LinearMap.ker Φ →ₗ[ZMod 2] (∀ n : Finset.Ico (M + step) N, TB n.1) :=
    LinearMap.pi fun n =>
      LinearMap.codRestrict (TB n.1) (winB n.1 ∘ₗ T.subtype ∘ₗ (LinearMap.ker Φ).subtype)
        fun u => hB u.1.1 u.1.2 (fun m hm =>
          congrArg Subtype.val (congrFun (LinearMap.mem_ker.1 u.2) ⟨m, hm⟩)) n.1 n.2
  have hΨ : Function.Bijective Ψ := by
    refine ⟨fun u w h => Subtype.ext (Subtype.ext (win_ext (fun n hn => ?_) fun n hn =>
      congrArg Subtype.val (congrFun h ⟨n, hn⟩))), fun t => ?_⟩
    · exact (congrArg Subtype.val (congrFun (LinearMap.mem_ker.1 u.2) ⟨n, hn⟩)).trans
        (congrArg Subtype.val (congrFun (LinearMap.mem_ker.1 w.2) ⟨n, hn⟩)).symm
    · refine ⟨⟨⟨∑ n : Finset.Ico (M + step) N, winInclB n.1 (t n).1,
        sum_mem fun n _ => hB' n.1 n.2 _ (t n).2⟩, LinearMap.mem_ker.2 (funext fun m =>
          Subtype.ext ?_)⟩, funext fun n => Subtype.ext ?_⟩
      · show winA m.1 (∑ n : Finset.Ico (M + step) N, winInclB n.1 (t n).1) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun n _ => winA_winInclB m.2 _
      · show winB n.1 (∑ m : Finset.Ico (M + step) N, winInclB m.1 (t m).1) = (t n).1
        rw [map_sum, Finset.sum_eq_single n
          (fun m _ hm => winB_winInclB_ne n.2 (fun h => hm (Subtype.ext h)) _) (by simp),
          winB_winInclB n.2]
  have : ∀ n : Finset.Ico M N, Module.Free (ZMod 2) (TA n.1) :=
    fun n => Module.Free.of_divisionRing (ZMod 2) (TA n.1)
  have : ∀ n : Finset.Ico (M + step) N, Module.Free (ZMod 2) (TB n.1) :=
    fun n => Module.Free.of_divisionRing (ZMod 2) (TB n.1)
  have h := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2) (V := T)
    (V₂ := ∀ n : Finset.Ico M N, TA n.1) Φ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, (LinearEquiv.ofBijective Ψ hΨ).finrank_eq,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype,
    Finset.sum_coe_sort (Finset.Ico M N) fun n => finrank (ZMod 2) (TA n),
    Finset.sum_coe_sort (Finset.Ico (M + step) N) fun n => finrank (ZMod 2) (TB n)] at h
  exact h.symm

end KnotFloer.PlusCone
