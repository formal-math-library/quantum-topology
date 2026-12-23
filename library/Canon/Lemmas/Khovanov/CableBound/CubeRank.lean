/-
The ranks of the homology of a cube of circles given by a permutation, and its two smoothings.
-/
import Canon.Lemmas.Khovanov.CableBound.PermCube
import Canon.Lemmas.Khovanov.CableBound.MatrixRank
import Canon.Lemmas.KhovanovR3.FlipCube

/-!
# Ranks of a cube of circles given by a permutation

The bidegree of a generator is read without orientations and symmetrically in the two smoothings:
`(2 h - n, 2 q - n)` for `n` crossings, `h` of them smoothed by `1`, and the quantum degree `q`
of the generator.  In these degrees a crossing gives the inequality
`rank D ≤ (tq)⁻¹ rank D₀ + tq rank D₁`.

## Main definitions and results

* `KhovanovB.PermCube.rank`: the rank of the homology modulo two in a bidegree.
* `KhovanovB.PermCube.rank_congr`: it depends only on the circles of the states.
* `KhovanovB.PermCube.resolve`, `KhovanovB.PermCube.rank_le_resolve`: smoothing one crossing.
-/

namespace KhovanovB

open Function Equiv CubeCommutes ReidemeisterII

namespace PermCube

variable {n n' : ℕ} (C : PermCube n) (C' : PermCube n')

/-- The height of a state. -/
def height (s : Fin n → Bool) : ℤ := ((Finset.univ.filter fun c => s c = true).card : ℤ)

/-- The weight of a label: `1` for the unit, `-1` for the other label. -/
def weight (b : Bool) : ℤ := if b then -1 else 1

/-- The bidegree of a generator, symmetric in the two smoothings. -/
noncomputable def deg (x : C.Gen) : ℤ × ℤ :=
  (2 * height x.1 - n, 2 * ((∑ a : C.Circle x.1, weight (x.2 a)) + height x.1) - n)

/-- The generators form a finite type. -/
noncomputable instance : Fintype C.Gen := by
  classical
  exact inferInstanceAs (Fintype (Σ s : Fin n → Bool, C.Circle s → Bool))

/-- Equality of generators is decidable. -/
noncomputable instance : DecidableEq C.Gen := Classical.decEq _

/-- The rank of the homology modulo two in the bidegree `(i, j)`. -/
noncomputable def rank (i j : ℤ) : ℕ := MatrixRank.rank C.mat C.deg i j

theorem height_update {s : Fin n → Bool} {c : Fin n} (hc : s c = false) :
    height (update s c true) = height s + 1 := by
  unfold height
  have h : (Finset.univ.filter fun k => update s c true k = true) =
      insert c (Finset.univ.filter fun k => s k = true) := by
    ext k
    rcases eq_or_ne k c with rfl | hk
    · simp
    · simp [hk]
  rw [h, Finset.card_insert_of_notMem (by simp [hc])]
  push_cast
  ring

theorem coeff_degree : ∀ a b c,
    (mulCoeff a b c ≠ 0 → weight c + 1 = weight a + weight b) ∧
    (comulCoeff a b c ≠ 0 → weight b + weight c + 1 = weight a) := by
  decide

/-- Along an edge that joins two circles a sum over the circles changes at these two only. -/
theorem sum_refines {X A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {f : X → A} {g : X → B} {p q : X}
    (hR : Refines f g p q) (hf : Surjective f) (hg : Surjective g) (F : A → ℤ) (G : B → ℤ)
    (hag : ∀ z, f z ≠ f p → f z ≠ f q → G (g z) = F (f z)) :
    ∑ a, F a = ∑ b, G b + F (f p) + F (f q) - G (g p) := by
  have hpq : f p ≠ f q := hR.1
  have h1 : ∑ a ∈ (Finset.univ.erase (f p)).erase (f q), F a =
      ∑ b ∈ Finset.univ.erase (g p), G b := by
    refine Finset.sum_bij (fun a _ => g (surjInv hf a)) (fun a ha => ?_) (fun a ha b hb h => ?_)
      (fun b hb => ?_) (fun a ha => ?_)
    · simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true] at ha ⊢
      intro h
      rcases (hR.2.2 _ _).1 h with h' | ⟨h' | h', -⟩
      · exact ha.2 ((surjInv_eq hf a).symm.trans h')
      · exact ha.2 ((surjInv_eq hf a).symm.trans h')
      · exact ha.1 ((surjInv_eq hf a).symm.trans h')
    · simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true] at ha hb
      rcases (hR.2.2 _ _).1 h with h' | ⟨h' | h', -⟩
      · rwa [surjInv_eq hf, surjInv_eq hf] at h'
      · exact absurd ((surjInv_eq hf a).symm.trans h') ha.2
      · exact absurd ((surjInv_eq hf a).symm.trans h') ha.1
    · obtain ⟨z, rfl⟩ := hg b
      simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true] at hb
      have hz1 : f z ≠ f p := fun h => hb ((hR.2.2 z p).2 (Or.inl h))
      have hz2 : f z ≠ f q := fun h => hb ((hR.2.2 z p).2 (Or.inr ⟨Or.inr h, Or.inl rfl⟩))
      exact ⟨f z, by simp [hz1, hz2], (hR.2.2 _ _).2 (Or.inl (surjInv_eq hf (f z)))⟩
    · simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true] at ha
      rw [hag _ (by rw [surjInv_eq hf]; exact ha.2) (by rw [surjInv_eq hf]; exact ha.1),
        surjInv_eq hf]
  have e1 := Finset.add_sum_erase (Finset.univ : Finset A) F (Finset.mem_univ (f p))
  have e2 := Finset.add_sum_erase ((Finset.univ : Finset A).erase (f p)) F (a := f q)
    (by simp [hpq.symm])
  have e3 := Finset.add_sum_erase (Finset.univ : Finset B) G (Finset.mem_univ (g p))
  linarith

/-- The differential raises the height by one and keeps the quantum degree. -/
theorem raises : MatrixRank.Raises C.mat C.deg := by
  intro x y hxy
  have hI := C.isCubeIncidence
  obtain ⟨c, hc, hy⟩ := hI.support x y hxy
  have hag : Agree C.circ C.fst C.snd x y c := by
    by_contra h
    exact hxy (hI.of_not_agree x y c hc hy h)
  obtain ⟨s, l⟩ := x
  obtain ⟨s', l'⟩ := y
  simp only at hc hy
  subst hy
  have hh := height_update (s := s) hc
  have hsum : (∑ a : C.Circle s, weight (l a)) =
      (∑ a : C.Circle (update s c true), weight (l' a)) + 1 := by
    rcases C.mergeOrSplit hc with hR | hR
    · have hval := hI.merge ⟨s, l⟩ ⟨update s c true, l'⟩ c hc rfl hag hR.1
      rw [hval, one_mul] at hxy
      have hm : mulCoeff (l (C.circ s (C.fst c))) (l (C.circ s (C.snd c)))
          (l' (C.circ (update s c true) (C.fst c))) ≠ 0 := fun h => hxy (by simp [mul₂, h])
      have := (coeff_degree _ _ _).1 hm
      rw [sum_refines hR (C.circ_surjective s) (C.circ_surjective _)
        (fun a => weight (l a)) (fun b => weight (l' b))
        fun z h1 h2 => congrArg weight (hag z h1 h2)]
      linarith
    · have hval := hI.split ⟨s, l⟩ ⟨update s c true, l'⟩ c hc rfl hag hR.2.1
      rw [hval, one_mul] at hxy
      have hm : comulCoeff (l (C.circ s (C.fst c))) (l' (C.circ (update s c true) (C.fst c)))
          (l' (C.circ (update s c true) (C.snd c))) ≠ 0 := fun h => hxy (by simp [comul₂, h])
      have := (coeff_degree _ _ _).2 hm
      rw [sum_refines hR (C.circ_surjective _) (C.circ_surjective s)
        (fun a => weight (l' a)) (fun b => weight (l b)) fun z h1 h2 =>
          congrArg weight (hag z (fun h => ?_) (fun h => ?_)).symm]
      · linarith
      · rcases (hR.2.2 z (C.fst c)).1 h with h' | ⟨h' | h', -⟩
        · exact h1 h'
        · exact h1 h'
        · exact h2 h'
      · rcases (hR.2.2 z (C.snd c)).1 h with h' | ⟨h' | h', -⟩
        · exact h2 h'
        · exact h1 h'
        · exact h2 h'
  refine Prod.ext ?_ ?_ <;> simp only [deg, hh]
  · ring
  · rw [hsum]; ring

/-- **The rank depends only on the circles of the states.**  If the circles of two cubes are
matched state by state along common points, their ranks agree. -/
theorem rank_congr (π : Fin n ≃ Fin n') {Y : Type*} (φ : Y → C.Pt) (φ' : Y → C'.Pt)
    (h : ∀ s : Fin n → Bool, KhovanovR3.Matches φ φ' (C.circ s) (C'.circ (s ∘ π.symm)))
    (i j : ℤ) : C.rank i j = C'.rank i j := by
  classical
  have key : ∀ x : C.Gen, ∃ x' : C'.Gen, x'.1 = x.1 ∘ π.symm ∧
      KhovanovR3.GenMatches φ φ' C.circ C'.circ x x' := fun x =>
    KhovanovR3.Matches.exists_gen C'.circ_surjective x (h x.1)
  choose f hf1 hf2 using key
  have hinj : Injective f := by
    intro x y hxy
    have hs : x.1 = y.1 := by
      have h1 := (hf1 x).symm.trans ((congrArg Sigma.fst hxy).trans (hf1 y))
      funext c
      simpa using congrFun h1 (π c)
    obtain ⟨s, l⟩ := x
    obtain ⟨t, l'⟩ := y
    simp only at hs
    subst hs
    congr 1
    funext a
    obtain ⟨z, rfl⟩ := C.circ_surjective s a
    obtain ⟨y₀, hy₀⟩ := (h s).cover z
    rw [hy₀]
    exact ((hf2 ⟨s, l⟩).2 y₀).symm.trans (by rw [hxy]; exact (hf2 ⟨s, l'⟩).2 y₀)
  have hsurj : Surjective f := by
    intro x'
    obtain ⟨x, hx1, hx2⟩ := KhovanovR3.Matches.exists_gen (φ := φ') (φ' := φ) C.circ_surjective x'
      (t := x'.1 ∘ π) (by
        have h' := (h (x'.1 ∘ π)).symm
        rwa [show (x'.1 ∘ π) ∘ π.symm = x'.1 by funext c; simp] at h')
    refine ⟨x, ?_⟩
    have hst : (f x).1 = x'.1 := by rw [hf1, hx1]; funext c; simp
    exact KhovanovR3.GenMatches.unique_right C'.circ_surjective (hf2 x)
      ⟨hx2.1.symm, fun y => (hx2.2 y).symm⟩ hst
  set e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hdeg : ∀ x, C'.deg (f x) = C.deg x := by
    intro x
    have hn : n = n' := by simpa using Fintype.card_congr π
    have hh : height (f x).1 = height x.1 := by
      rw [hf1]
      unfold height
      congr 1
      refine Finset.card_bij' (fun c _ => π.symm c) (fun c _ => π c) ?_ ?_ ?_ ?_ <;> simp
    have hw := KhovanovR3.GenMatches.sum_label C.circ_surjective C'.circ_surjective (hf2 x) weight
    refine Prod.ext ?_ ?_ <;> simp only [deg, hh, hw, hn]
  symm
  rw [rank, rank, MatrixRank.rank_eq_of_equiv C'.mat C'.deg C.mat C.deg e (fun x y => ?_) 0 0
    (fun x => by rw [show e x = f x from rfl, hdeg]; simp) i j, sub_zero, sub_zero]
  show C.mat x y = C'.mat (f x) (f y)
  by_cases hxy : ∃ c, x.1 c = false ∧ y.1 = update x.1 c true
  · obtain ⟨c, hc, hy⟩ := hxy
    have hc' : (f x).1 (π c) = false := by simpa [hf1] using hc
    have hy' : (f y).1 = update (f x).1 (π c) true := by
      rw [hf1, hf1, hy]
      funext d
      rcases eq_or_ne d (π c) with rfl | hd
      · simp
      · rw [comp_apply, update_of_ne hd,
          update_of_ne (fun e => hd (by rw [← e, π.apply_symm_apply]))]
        rfl
    exact (KhovanovR3.inc_eq_of_genMatches C.isCubeIncidence C'.isCubeIncidence mul₂_comm
      comul₂_comm hc hy hc' hy' (C.mergeOrSplit hc) (C'.mergeOrSplit hc') (hf2 x) (hf2 y) rfl).symm
  · rw [of_not_not fun h0 => hxy (C.isCubeIncidence.support x y h0)]
    symm
    refine of_not_not fun h0 => ?_
    obtain ⟨c', hc', hy'⟩ := C'.isCubeIncidence.support (f x) (f y) h0
    refine hxy ⟨π.symm c', by simpa [hf1] using hc', ?_⟩
    funext d
    have h1 := congrFun hy' (π d)
    rcases eq_or_ne d (π.symm c') with rfl | hd
    · simpa [hf1] using h1
    · rw [update_of_ne hd]
      rw [update_of_ne (fun e => hd (by rw [← e, π.symm_apply_apply]))] at h1
      simpa [hf1] using h1

/-! ### Smoothing one crossing -/

/-- The cube with the crossing `c` smoothed by `b`. -/
noncomputable def resolve (C : PermCube (n + 1)) (c : Fin (n + 1)) (b : Bool) : PermCube n where
  Pt := C.Pt
  flow := C.step (Fin.insertNth c b fun _ => false)
  mark m := C.mark (c.succAbove m.1, m.2)
  mark_injective m m' h := by
    have h1 := C.mark_injective h
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext (Fin.succAbove_right_injective h1.1) h1.2

theorem step_resolve (C : PermCube (n + 1)) (c : Fin (n + 1)) (b : Bool) (s : Fin n → Bool) :
    (C.resolve c b).step s = C.step (Fin.insertNth c b s) := by
  refine Equiv.ext fun x => ?_
  show C.step (Fin.insertNth c b fun _ => false) ((C.resolve c b).exchange s x) = _
  by_cases hx : ∃ m, (C.resolve c b).mark m = x
  · obtain ⟨⟨d, v⟩, rfl⟩ := hx
    rw [exchange_mark]
    show C.step _ (C.mark (c.succAbove d, v ^^ s d)) = C.step _ (C.mark (c.succAbove d, v))
    simp [step_mark]
  · rw [exchange_of_forall_ne _ _ fun m hm => hx ⟨m, hm⟩]
    by_cases hm : ∃ m, C.mark m = x
    · obtain ⟨⟨d, v⟩, rfl⟩ := hm
      rcases Fin.eq_self_or_eq_succAbove c d with rfl | ⟨d', rfl⟩
      · exact (C.step_mark _ d v).trans (Eq.trans (by simp) (C.step_mark _ d v).symm)
      · exact absurd ⟨(d', v), rfl⟩ hx
    · exact (C.step_of_forall_ne _ fun m e => hm ⟨m, e⟩).trans
        (C.step_of_forall_ne _ fun m e => hm ⟨m, e⟩).symm

theorem circ_resolve_eq_iff (C : PermCube (n + 1)) (c : Fin (n + 1)) (b : Bool)
    (s : Fin n → Bool) (x y : C.Pt) :
    (C.resolve c b).circ s x = (C.resolve c b).circ s y ↔
      C.circ (Fin.insertNth c b s) x = C.circ (Fin.insertNth c b s) y := by
  refine ((C.resolve c b).circ_eq_iff).trans (Iff.trans ?_ C.circ_eq_iff.symm)
  rw [step_resolve]
  rfl

theorem matches_resolve (C : PermCube (n + 1)) (c : Fin (n + 1)) (b : Bool) (s : Fin n → Bool) :
    KhovanovR3.Matches (Y := C.Pt) id id ((C.resolve c b).circ s)
      (C.circ (Fin.insertNth c b s)) :=
  ⟨fun x => ⟨x, rfl⟩, fun x => ⟨x, rfl⟩, fun x y => C.circ_resolve_eq_iff c b s x y⟩

theorem height_insertNth (c : Fin (n + 1)) (b : Bool) (s : Fin n → Bool) :
    height (Fin.insertNth c b s) = height s + if b then 1 else 0 := by
  have key : ∀ {m : ℕ} (t : Fin m → Bool), height t = ∑ k, if t k then (1 : ℤ) else 0 := by
    intro m t
    simp [height, Finset.sum_boole]
  rw [key, key, Fin.sum_univ_succAbove _ c]
  simp [add_comm]

/-- **The inequality at a crossing.** -/
theorem rank_le_resolve (C : PermCube (n + 1)) (c : Fin (n + 1)) (i j : ℤ) :
    C.rank i j ≤ (C.resolve c false).rank (i + 1) (j + 1) +
      (C.resolve c true).rank (i - 1) (j - 1) := by
  classical
  have key : ∀ (b : Bool) (x : (C.resolve c b).Gen), ∃ x' : C.Gen,
      x'.1 = Fin.insertNth c b x.1 ∧
        KhovanovR3.GenMatches (Y := C.Pt) id id (C.resolve c b).circ C.circ x x' := fun b x =>
    KhovanovR3.Matches.exists_gen C.circ_surjective x (C.matches_resolve c b x.1)
  choose f hf1 hf2 using key
  have hinj : ∀ b, Injective (f b) := by
    intro b x y hxy
    have hs : x.1 = y.1 := by
      have h1 := (hf1 b x).symm.trans ((congrArg Sigma.fst hxy).trans (hf1 b y))
      funext d
      simpa using congrFun h1 (c.succAbove d)
    obtain ⟨s, l⟩ := x
    obtain ⟨t, l'⟩ := y
    simp only at hs
    subst hs
    congr 1
    funext a
    obtain ⟨z, rfl⟩ := (C.resolve c b).circ_surjective s a
    exact ((hf2 b ⟨s, l⟩).2 z).symm.trans (by rw [hxy]; exact (hf2 b ⟨s, l'⟩).2 z)
  let g : (C.resolve c false).Gen ⊕ (C.resolve c true).Gen → C.Gen := Sum.elim (f false) (f true)
  have hc : ∀ b x, (f b x).1 c = b := fun b x => by rw [hf1]; simp
  have hbij : Bijective g := by
    refine ⟨?_, fun x' => ?_⟩
    · rintro (x | x) (y | y) hxy
      · exact congrArg _ (hinj false hxy)
      · have := hc false x; rw [show f false x = f true y from hxy, hc] at this; cases this
      · have := hc true x; rw [show f true x = f false y from hxy, hc] at this; cases this
      · exact congrArg _ (hinj true hxy)
    · obtain ⟨b, hb⟩ : ∃ b, x'.1 c = b := ⟨_, rfl⟩
      obtain ⟨x, hx1, hx2⟩ := KhovanovR3.Matches.exists_gen (φ := id) (φ' := id)
        (C.resolve c b).circ_surjective x' (t := x'.1 ∘ c.succAbove) (by
          have h' := (C.matches_resolve c b (x'.1 ∘ c.succAbove)).symm
          rwa [show Fin.insertNth c b (x'.1 ∘ c.succAbove) = x'.1 by
            rw [← hb]; exact Fin.insertNth_self_removeNth c x'.1] at h')
      have hfx : f b x = x' := KhovanovR3.GenMatches.unique_right C.circ_surjective (hf2 b x)
        ⟨hx2.1.symm, fun y => (hx2.2 y).symm⟩ (by
          rw [hf1, hx1, ← hb]; exact Fin.insertNth_self_removeNth c x'.1)
      cases b
      · exact ⟨Sum.inl x, hfx⟩
      · exact ⟨Sum.inr x, hfx⟩
  set e := Equiv.ofBijective g hbij
  have hdeg : ∀ b x, C.deg (f b x) =
      (((C.resolve c b).deg x).1 + (if b then 1 else -1),
        ((C.resolve c b).deg x).2 + (if b then 1 else -1)) := by
    intro b x
    have hw := KhovanovR3.GenMatches.sum_label (C.resolve c b).circ_surjective C.circ_surjective
      (hf2 b x) weight
    have hh : height (f b x).1 = height x.1 + if b then 1 else 0 := by
      rw [hf1, height_insertNth]
    refine Prod.ext ?_ ?_ <;> simp only [deg, hh, hw] <;> cases b <;> simp <;> ring
  have hblock : ∀ b x y, C.mat (f b x) (f b y) = (C.resolve c b).mat x y := by
    intro b x y
    by_cases hxy : ∃ d, x.1 d = false ∧ y.1 = update x.1 d true
    · obtain ⟨d, hd, hy⟩ := hxy
      have hd' : (f b x).1 (c.succAbove d) = false := by simpa [hf1] using hd
      have hy' : (f b y).1 = update (f b x).1 (c.succAbove d) true := by
        rw [hf1, hf1, hy, Fin.insertNth_update]
      exact KhovanovR3.inc_eq_of_genMatches (C.resolve c b).isCubeIncidence C.isCubeIncidence
        mul₂_comm comul₂_comm hd hy hd' hy' ((C.resolve c b).mergeOrSplit hd)
        (C.mergeOrSplit hd') (hf2 b x) (hf2 b y) rfl
    · rw [of_not_not fun h0 => hxy ((C.resolve c b).isCubeIncidence.support x y h0)]
      refine of_not_not fun h0 => ?_
      obtain ⟨d, hd, hy'⟩ := C.isCubeIncidence.support _ _ h0
      rcases Fin.eq_self_or_eq_succAbove c d with rfl | ⟨d', rfl⟩
      · have h1 := congrFun hy' d
        rw [update_self, hc] at h1
        rw [hc] at hd
        subst hd
        exact Bool.false_ne_true h1
      · refine hxy ⟨d', by simpa [hf1] using hd, funext fun k => ?_⟩
        have h1 := congrFun hy' (c.succAbove k)
        rcases eq_or_ne k d' with rfl | hk
        · simpa [hf1] using h1
        · rw [update_of_ne hk]
          rw [update_of_ne fun e => hk (Fin.succAbove_right_injective e)] at h1
          simpa [hf1] using h1
  have hzero : ∀ x y, C.mat (f true x) (f false y) = 0 := by
    intro x y
    refine of_not_not fun h0 => ?_
    obtain ⟨d, hd, hy'⟩ := C.isCubeIncidence.support _ _ h0
    have h1 := congrFun hy' c
    rw [hc] at h1
    rcases eq_or_ne c d with rfl | hcd
    · rw [hc] at hd; cases hd
    · rw [update_of_ne hcd, hc] at h1; cases h1
  refine (MatrixRank.rank_le_add C.mat C.mat_mul_self C.deg C.raises e (C.resolve c false).mat
    (C.resolve c true).mat (fun x y => (hblock false x y).symm)
    (fun x y => (hblock true x y).symm) hzero i j).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · show MatrixRank.rank (C.resolve c false).mat (fun x => C.deg (f false x)) i j = _
    rw [MatrixRank.rank_eq_of_equiv (C.resolve c false).mat (fun x => C.deg (f false x))
      (C.resolve c false).mat (C.resolve c false).deg (Equiv.refl _) (fun _ _ => rfl) (-1) (-1)
      (fun x => by simpa using hdeg false x)]
    simp [rank]
  · show MatrixRank.rank (C.resolve c true).mat (fun x => C.deg (f true x)) i j = _
    rw [MatrixRank.rank_eq_of_equiv (C.resolve c true).mat (fun x => C.deg (f true x))
      (C.resolve c true).mat (C.resolve c true).deg (Equiv.refl _) (fun _ _ => rfl) 1 1
      (fun x => by simpa using hdeg true x)]
    simp [rank]

/-- **Where no generator lives the rank is zero.** -/
theorem rank_eq_zero {i j : ℤ} (h : ∀ x, C.deg x ≠ (i, j)) : C.rank i j = 0 :=
  MatrixRank.rank_eq_zero _ h

/-- No generator lies above the number of crossings. -/
theorem rank_eq_zero_of_lt {i : ℤ} (h : (n : ℤ) < i) (j : ℤ) : C.rank i j = 0 := by
  refine C.rank_eq_zero fun x hx => ?_
  have h1 := congrArg Prod.fst hx
  have h2 : height x.1 ≤ (n : ℤ) := by
    unfold height
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  simp only [deg] at h1
  omega

end PermCube

end KhovanovB
