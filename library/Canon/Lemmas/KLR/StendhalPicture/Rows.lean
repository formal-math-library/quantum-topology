import Canon.Lemmas.KLR.StendhalNeighbours
import Canon.Lemmas.KLR.StendhalPicture.Reading

/-!
# The rows of a drawn Stendhal diagram

The strands at pairwise different horizontal positions stand in a row. When two neighbouring strands
change places and all the others keep their order, the new row arises from the old one by drawing
the crossing of the two strands.
-/

universe u

namespace KLR

open scoped Topology
open KLRAlgebra (Seq lo hi)
open StendhalDiagram (Piece Neighbours)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StrandRow

/-- The strands at the horizontal positions `x` stand in the row `r`. -/
structure Fits (r : StrandRow l ν) (x : Strand l ν → ℝ) : Prop where
  /-- The black strands are listed from the left. -/
  strictMono : StrictMono fun j => x (Sum.inr (r.order j))
  /-- The black strands on the left of a red strand are counted. -/
  lt_kappa_iff : ∀ (m : Fin l) (j : Fin (Multiset.card ν)),
    (j : ℕ) < r.kappa m ↔ x (Sum.inr (r.order j)) < x (Sum.inl m)

variable {r r' : StrandRow l ν} {x x' : Strand l ν → ℝ}

/-- Strands at different positions stand in the row in which they are sorted and counted. -/
theorem fits_sort (hx : Function.Injective x) (ho : r.order = Tuple.sort fun a => x (Sum.inr a))
    (hk : ∀ m, (r.kappa m : ℕ) =
      (Finset.univ.filter fun a => x (Sum.inr a) < x (Sum.inl m)).card) : r.Fits x := by
  have hs : StrictMono fun j => x (Sum.inr (r.order j)) := by
    rw [ho]
    exact (Tuple.monotone_sort fun a => x (Sum.inr a)).strictMono_of_injective
      (hx.comp (Sum.inr_injective.comp (Equiv.injective _)))
  refine ⟨hs, fun m j => ?_⟩
  have e : (Finset.univ.filter fun j => x (Sum.inr (r.order j)) < x (Sum.inl m)).card =
      (Finset.univ.filter fun a => x (Sum.inr a) < x (Sum.inl m)).card :=
    Finset.card_equiv r.order (by simp)
  rw [← Tuple.lt_card_lt_iff_apply_lt_of_monotone (f := fun j => x (Sum.inr (r.order j)))
    hs.monotone, e, hk]

/-- The order of the positions determines the row. -/
theorem Fits.congr (h : r.Fits x) (hx : ∀ s t, x s < x t ↔ x' s < x' t) : r.Fits x' :=
  ⟨fun _ _ hij => (hx _ _).1 (h.strictMono hij), fun m j => (h.lt_kappa_iff m j).trans (hx _ _)⟩

/-- The order of the black strands is determined by their positions. -/
theorem order_eq (h : StrictMono fun j => x (Sum.inr (r.order j)))
    (h' : StrictMono fun j => x (Sum.inr (r'.order j))) : r.order = r'.order := by
  have e := Tuple.unique_monotone (f := fun a => x (Sum.inr a)) h.monotone h'.monotone
  have hi : Function.Injective fun a => x (Sum.inr a) := fun a b hab => by
    have := h.injective (a₁ := r.order.symm a) (a₂ := r.order.symm b) (by simpa using hab)
    simpa using this
  exact Equiv.ext fun j => hi (congrFun e j)

/-- The positions determine the row. -/
theorem Fits.eq (h : r.Fits x) (h' : r'.Fits x) : r = r' := by
  have e := order_eq h.strictMono h'.strictMono
  refine StrandRow.ext e (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
  have key : ∀ j : Fin (Multiset.card ν), (j : ℕ) < r.kappa m ↔ (j : ℕ) < r'.kappa m := fun j => by
    rw [h.lt_kappa_iff, h'.lt_kappa_iff, e]
  have h1 := (r.kappa m).is_le
  have h2 := (r'.kappa m).is_le
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd ((key ⟨r.kappa m, by omega⟩).2 hlt) (lt_irrefl _)
  · exact absurd ((key ⟨r'.kappa m, by omega⟩).1 hlt) (lt_irrefl _)

/-- The position of a strand in the row. -/
theorem Fits.lt_iff (h : r.Fits x) (a b : Fin (Multiset.card ν)) :
    x (Sum.inr a) < x (Sum.inr b) ↔ r.order.symm a < r.order.symm b := by
  have := h.strictMono.lt_iff_lt (a := r.order.symm a) (b := r.order.symm b)
  simpa using this

/-- The position of a black strand compared with a red strand. -/
theorem Fits.lt_red_iff (h : r.Fits x) (a : Fin (Multiset.card ν)) (m : Fin l) :
    x (Sum.inr a) < x (Sum.inl m) ↔ (r.order.symm a : ℕ) < r.kappa m := by
  rw [h.lt_kappa_iff, Equiv.apply_symm_apply]

/-- A black strand next to a red strand on its right passes to its left. -/
theorem Fits.step (h : r.Fits x) (h' : r'.Fits x') {m : Fin l} {b : Fin (Multiset.card ν)}
    (h1 : ∀ u v, s(u, v) ≠ s(Sum.inl m, Sum.inr b) → (x u < x v ↔ x' u < x' v))
    (hx : x (Sum.inl m) < x (Sum.inr b)) (hx' : x' (Sum.inr b) < x' (Sum.inl m))
    (h3 : ∀ u, u ≠ Sum.inl m → u ≠ Sum.inr b → (x u < x (Sum.inl m) ↔ x u < x (Sum.inr b)))
    (i : Seq ν) :
    r'.order = r.order ∧ ∃ hs : (r.triple i : StendhalTriple lam ν).Step m (r'.triple i),
      r.order hs.strand = b := by
  have ho : r.order = r'.order := order_eq (x := x') (fun j k hjk => (h1 _ _ (by simp)).1
    (h.strictMono hjk)) h'.strictMono
  -- the black strand `b` is the first one on the right of the red strand
  have hb : (r.order.symm b : ℕ) = r.kappa m := by
    refine le_antisymm ?_ (not_lt.1 fun hlt => lt_asymm hx ((h.lt_red_iff b m).2 hlt))
    by_contra! hlt
    have hk := (r.order.symm b).isLt
    set c := r.order ⟨r.kappa m, by omega⟩ with hc
    have hcb : x (Sum.inr c) < x (Sum.inr b) := (h.lt_iff c b).2 (by
      rw [hc, Equiv.symm_apply_apply]; exact hlt)
    have hcm := (h3 (Sum.inr c) (by simp) (fun e => hcb.ne (by rw [e]))).2 hcb
    rw [h.lt_red_iff, hc, Equiv.symm_apply_apply] at hcm
    exact lt_irrefl _ hcm
  have hb' : (r'.order.symm b : ℕ) = r.kappa m := by rw [← ho, hb]
  have hmem : ∀ (m' : Fin l) (j : Fin (Multiset.card ν)), m' ≠ m ∨ r.order j ≠ b →
      ((j : ℕ) < r'.kappa m' ↔ (j : ℕ) < r.kappa m') := fun m' j hne => by
    rw [h'.lt_kappa_iff, h.lt_kappa_iff, ← ho]
    refine (h1 _ _ fun e => ?_).symm
    simp only [Sym2.eq_iff, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, and_false, false_or] at e
    exact hne.elim (fun h => h e.2) fun h => h e.1
  have hkm : (r'.kappa m : ℕ) = r.kappa m + 1 := by
    have hl : (r.kappa m : ℕ) < r'.kappa m := by
      rw [← hb']; exact (h'.lt_red_iff b m).1 hx'
    refine le_antisymm ?_ hl
    by_contra! hlt
    have h2 := (r'.kappa m).is_le
    have h3 := (hmem m ⟨r.kappa m + 1, by omega⟩ (Or.inr fun e => ?_)).1 hlt
    · exact absurd h3 (by simp)
    · have := congrArg (fun z => (r.order.symm z : ℕ)) e
      simp only [Equiv.symm_apply_apply] at this
      omega
  refine ⟨ho.symm, ⟨?_, hkm, fun m' hm' => ?_⟩, ?_⟩
  · exact Subtype.ext (by simp only [triple, ho])
  · refine Fin.ext ?_
    have h2 := (r'.kappa m').is_le
    have h3 := (r.kappa m').is_le
    show (r'.kappa m' : ℕ) = r.kappa m'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd ((hmem m' ⟨r'.kappa m', by omega⟩ (Or.inl hm')).2 hlt) (lt_irrefl _)
    · exact absurd ((hmem m' ⟨r.kappa m', by omega⟩ (Or.inl hm')).1 hlt) (lt_irrefl _)
  · rw [← Equiv.eq_symm_apply]
    exact Fin.ext hb.symm

/-- The value of the transposition of two neighbouring positions. -/
theorem val_swap {n : ℕ} (j : Fin (n - 1)) (k : Fin n) :
    (Equiv.swap (lo j) (hi j) k : ℕ) =
      if (k : ℕ) = j then (j : ℕ) + 1 else if (k : ℕ) = j + 1 then (j : ℕ) else k := by
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff, lo, hi]
  split_ifs <;> rfl

/-- Two neighbouring black strands change places. -/
theorem Fits.cross (h : r.Fits x) (h' : r'.Fits x') (hinj : Function.Injective x)
    {a b : Fin (Multiset.card ν)}
    (h1 : ∀ u v, s(u, v) ≠ s(Sum.inr a, Sum.inr b) → (x u < x v ↔ x' u < x' v))
    (hx : x (Sum.inr a) < x (Sum.inr b)) (hx' : x' (Sum.inr b) < x' (Sum.inr a))
    (h3 : ∀ u, u ≠ Sum.inr a → u ≠ Sum.inr b → (x u < x (Sum.inr a) ↔ x u < x (Sum.inr b)))
    (i : Seq ν) : ∃ p : Piece lam ν, Draws i r s(Sum.inr a, Sum.inr b) p r' := by
  have hab := (h.lt_iff a b).1 hx
  have hk := (r.order.symm b).isLt
  -- the strand `b` is the next one after `a`
  have hb : (r.order.symm b : ℕ) = r.order.symm a + 1 := by
    refine le_antisymm ?_ hab
    by_contra! hlt
    set c := r.order ⟨r.order.symm a + 1, by omega⟩ with hc
    have hcs : (r.order.symm c : ℕ) = r.order.symm a + 1 := by rw [hc, Equiv.symm_apply_apply]
    have hcb : x (Sum.inr c) < x (Sum.inr b) := (h.lt_iff c b).2 (by
      rw [Fin.lt_def, hcs]; exact hlt)
    have hac : x (Sum.inr a) < x (Sum.inr c) := (h.lt_iff a c).2 (by
      rw [Fin.lt_def, hcs]; exact Nat.lt_succ_self _)
    exact lt_asymm hac ((h3 (Sum.inr c) (fun e => hac.ne' (by rw [e])) fun e =>
      hcb.ne (by rw [e])).2 hcb)
  set j : Fin (Multiset.card ν - 1) := ⟨r.order.symm a, by omega⟩ with hj
  have ha' : r.order (lo j) = a := by rw [← Equiv.eq_symm_apply]; exact Fin.ext rfl
  have hb' : r.order (hi j) = b := by rw [← Equiv.eq_symm_apply]; exact Fin.ext hb.symm
  -- no red strand stands between them
  have hm : ∀ m, (r.kappa m : ℕ) ≠ j + 1 := fun m hm => by
    have hm' : (r.kappa m : ℕ) = r.order.symm a + 1 := hm
    have h4 : x (Sum.inr a) < x (Sum.inl m) := (h.lt_red_iff a m).2 (by omega)
    have h5 : ¬ x (Sum.inr b) < x (Sum.inl m) := fun hlt => by
      have := (h.lt_red_iff b m).1 hlt
      omega
    exact lt_asymm h4 ((h3 (Sum.inl m) (by simp) (by simp)).2
      ((not_lt.1 h5).lt_of_ne fun e => by simpa using hinj e))
  have hr : r' = ⟨(Equiv.swap (lo j) (hi j)).trans r.order, r.kappa⟩ := by
    refine h'.eq ⟨fun k k' hkk' => ?_, fun m k => ?_⟩
    · simp only [Equiv.trans_apply]
      by_cases hjk : k = lo j ∧ k' = hi j
      · rw [hjk.1, hjk.2, Equiv.swap_apply_left, Equiv.swap_apply_right, ha', hb']
        exact hx'
      · refine (h1 _ _ fun e => hjk ?_).1 (h.strictMono ?_)
        · rw [← ha', ← hb'] at e
          simp only [Sym2.eq_iff, Sum.inr.injEq, r.order.apply_eq_iff_eq] at e
          rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at e1
            rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at e2
            rw [e1, e2] at hkk'
            exact absurd hkk' (by simp [Fin.lt_def, lo, hi])
          · rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at e1
            rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at e2
            exact ⟨e1, e2⟩
        · rw [Fin.lt_def, val_swap, val_swap]
          have h6 : (k : ℕ) < k' := hkk'
          have h7 : ¬ ((k : ℕ) = j ∧ (k' : ℕ) = j + 1) := fun e =>
            hjk ⟨Fin.ext e.1, Fin.ext e.2⟩
          split_ifs <;> omega
    · simp only [Equiv.trans_apply]
      rw [← h1 _ _ (by simp), ← h.lt_kappa_iff, val_swap]
      have h6 := hm m
      split_ifs <;> omega
  rw [hr, ← ha', ← hb']
  exact ⟨_, Draws.cross r j (StendhalTriple.neighbours_of_adjacent hm)⟩

/-- **A crossing is drawn as a piece.** When the neighbouring strands `s` and `t`, not both red,
change places and the other strands keep their order, the crossing of `s` and `t` leads from the old
row to the new one. -/
theorem Fits.exists_draws (h : r.Fits x) (h' : r'.Fits x') (hinj : Function.Injective x)
    {s t : Strand l ν} (hred : ∀ m m', s(s, t) ≠ s(Sum.inl m, Sum.inl m'))
    (h1 : ∀ u v, s(u, v) ≠ s(s, t) → (x u < x v ↔ x' u < x' v))
    (hx : x s < x t) (hx' : x' t < x' s)
    (h3 : ∀ u, u ≠ s → u ≠ t → (x u < x s ↔ x u < x t)) (i : Seq ν) :
    ∃ p : Piece lam ν, Draws i r s(s, t) p r' := by
  rcases s with m | a <;> rcases t with m' | b
  · exact absurd rfl (hred m m')
  · obtain ⟨ho, hs, hb⟩ := h.step (lam := lam) h' h1 hx hx' h3 i
    exact ⟨_, hb ▸ Draws.left r r' m ho hs⟩
  · have h1' : ∀ u v, s(u, v) ≠ s(Sum.inl m', Sum.inr a) → (x' u < x' v ↔ x u < x v) :=
      fun u v e => (h1 u v (by rwa [Sym2.eq_swap (a := Sum.inr a)])).symm
    obtain ⟨ho, hs, hb⟩ := h'.step (lam := lam) h h1' hx' hx (fun u hu hu' => by
      rw [h1' _ _ (by simp [hu']), h1' _ _ (by simp [hu])]
      exact (h3 u hu' hu).symm) i
    refine ⟨StendhalDiagram.right m' (r'.triple i) (r.triple i), ?_⟩
    rw [Sym2.eq_swap, ← hb]
    exact Draws.right r' r m' ho hs
  · exact h.cross h' hinj h1 hx hx' h3 i

end StrandRow

namespace StendhalPicture

open StrandRow

variable {P : StendhalPicture lam ν}

/-- Where no strands meet, the strands stand in the row read off there. -/
theorem fits_row {y : unitInterval} (hy : ∀ s t, s ≠ t → P.curve s y ≠ P.curve t y) :
    (P.row y).Fits fun s => P.curve s y :=
  fits_sort (r := P.row y) (x := fun s => P.curve s y) (fun s t h => by
    by_contra hne; exact hy _ _ hne h) rfl fun _ => rfl

/-- Strands that do not meet between two heights keep their order. -/
theorem lt_iff_lt_of_ne {s t : Strand l ν} {y z : unitInterval} (hyz : y ≤ z)
    (h : ∀ u, y ≤ u → u ≤ z → P.curve s u ≠ P.curve t u) :
    P.curve s y < P.curve t y ↔ P.curve s z < P.curve t z := by
  have key : ∀ {s t : Strand l ν}, (∀ u, y ≤ u → u ≤ z → P.curve s u ≠ P.curve t u) →
      P.curve s y < P.curve t y → P.curve s z < P.curve t z := fun {s t} h h1 => by
    by_contra! h2
    obtain ⟨u, hu, e⟩ := (isPreconnected_Icc (a := y) (b := z)).intermediate_value₂
      (Set.left_mem_Icc.2 hyz) (Set.right_mem_Icc.2 hyz) (P.curve s).continuous.continuousOn
      (P.curve t).continuous.continuousOn h1.le h2
    exact h u hu.1 hu.2 e
  refine ⟨key h, fun h1 => ?_⟩
  by_contra! h2
  exact lt_asymm h1 (key (fun u hu hu' e => h u hu hu' e.symm)
    (h2.lt_of_ne fun e => h y le_rfl hyz e.symm))

/-- Strands that cross once between two heights change their order. -/
theorem lt_iff_lt_of_cross {s t : Strand l ν} {y h z : unitInterval} (hyh : y < h) (hhz : h < z)
    (hst : s ≠ t) (e : P.curve s h = P.curve t h)
    (hu : ∀ u, y ≤ u → u ≤ z → P.curve s u = P.curve t u → u = h) :
    P.curve s y < P.curve t y ↔ P.curve t z < P.curve s z := by
  have key : ∀ {s t : Strand l ν}, (∀ u, y ≤ u → u ≤ z → P.curve s u = P.curve t u → u = h) →
      (∀ᶠ u in 𝓝[<] h, P.curve s u < P.curve t u) → (∀ᶠ u in 𝓝[>] h, P.curve t u < P.curve s u) →
      P.curve s y < P.curve t y ∧ P.curve t z < P.curve s z := fun {s t} hu h1 h2 => by
    have := nhdsLT_neBot_of_exists_lt ⟨y, hyh⟩
    have := nhdsGT_neBot_of_exists_gt ⟨z, hhz⟩
    obtain ⟨u, hu1, hu2⟩ := (h1.and (Ioo_mem_nhdsLT hyh)).exists
    obtain ⟨v, hv1, hv2⟩ := (h2.and (Ioo_mem_nhdsGT hhz)).exists
    exact ⟨(lt_iff_lt_of_ne hu2.1.le fun w hw hw' e =>
        (hw'.trans_lt hu2.2).ne (hu w hw (hw'.trans (hu2.2.trans hhz).le) e)).2 hu1,
      (lt_iff_lt_of_ne hv2.2.le fun w hw hw' e =>
        (hv2.1.trans_le hw).ne' (hu w ((hyh.trans hv2.1).le.trans hw) hw' e.symm)).1 hv1⟩
  rcases (P.crosses hst e).2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact iff_of_true (key hu h1 h2).1 (key hu h1 h2).2
  · have h3 := key (fun u hy hz e => hu u hy hz e.symm) h1 h2
    exact iff_of_false (lt_asymm h3.1) (lt_asymm h3.2)

/-- Crossings and dots lie between the bottom and the top. -/
theorem HasEvent.pos_and_lt {y : unitInterval} {e : Sym2 (Strand l ν)} (h : P.HasEvent y e) :
    0 < y ∧ y < 1 := by
  rcases h with ⟨s, t, hst, h, -⟩ | ⟨a, h, -⟩
  · exact ⟨(P.crosses hst h).1, (P.crosses hst h).2.1⟩
  · exact ⟨(P.dot_free h).1, (P.dot_free h).2.1⟩

/-- The crossing or dot between two heights leads from the lower row to the upper one. -/
theorem exists_draws {y h z : unitInterval} {e : Sym2 (Strand l ν)} (hyh : y < h) (hhz : h < z)
    (he : P.HasEvent h e)
    (hu : ∀ u e', y ≤ u → u ≤ z → P.HasEvent u e' → u = h ∧ e' = e) :
    ∃ p : Piece lam ν, Draws P.label (P.row y) e p (P.row z) := by
  have hcl : ∀ u, y ≤ u → u ≤ z → u ≠ h → ∀ s t, s ≠ t → P.curve s u ≠ P.curve t u :=
    fun u hy hz hne s t hst e' => hne (hu u _ hy hz (Or.inl ⟨s, t, hst, e', rfl⟩)).1
  have hy := fits_row (hcl y le_rfl (hyh.trans hhz).le hyh.ne)
  have hz := fits_row (hcl z (hyh.trans hhz).le le_rfl hhz.ne')
  have h1 : ∀ u v, s(u, v) ≠ e → (P.curve u y < P.curve v y ↔ P.curve u z < P.curve v z) := by
    intro u v hne
    rcases eq_or_ne u v with rfl | huv
    · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · exact lt_iff_lt_of_ne (hyh.trans hhz).le fun w hw hw' e' =>
        hne (hu w _ hw hw' (Or.inl ⟨u, v, huv, e', rfl⟩)).2
  rcases he with ⟨s, t, hst, e', rfl⟩ | ⟨a, ha, rfl⟩
  · -- a crossing
    have hinj : Function.Injective fun s => P.curve s y := fun u v huv => by
      by_contra hne
      exact hcl y le_rfl (hyh.trans hhz).le hyh.ne u v hne huv
    have key : ∀ {s t : Strand l ν}, s ≠ t → P.curve s h = P.curve t h →
        (∀ u v, s(u, v) ≠ s(s, t) → (P.curve u y < P.curve v y ↔ P.curve u z < P.curve v z)) →
        (∀ u, y ≤ u → u ≤ z → P.curve s u = P.curve t u → u = h) →
        P.curve s y < P.curve t y → ∃ p : Piece lam ν,
          Draws P.label (P.row y) s(s, t) p (P.row z) := fun {s t} hst e' h1 hu' hlt => by
      refine hy.exists_draws hz hinj (fun m m' e'' => ?_) h1 hlt
        ((lt_iff_lt_of_cross hyh hhz hst e' hu').1 hlt) (fun u hus hut => ?_) P.label
      · have hmm : m ≠ m' := fun e3 => hst (by
          rw [e3] at e''
          rcases Sym2.eq_iff.1 e'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
        have hne : P.curve (Sum.inl m) h ≠ P.curve (Sum.inl m') h := by
          rcases hmm.lt_or_gt with hlt | hlt
          · exact (P.red_lt hlt h).ne
          · exact (P.red_lt hlt h).ne'
        rcases Sym2.eq_iff.1 e'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne e'
        · exact hne e'.symm
      · have h4 : ∀ r, r ∈ s(s, t) → (P.curve u y < P.curve r y ↔ P.curve u h < P.curve r h) :=
          fun r hr => lt_iff_lt_of_ne hyh.le fun w hw hw' e3 => by
            have hur : u ≠ r := fun e4 => by
              rcases Sym2.mem_iff.1 hr with rfl | rfl
              · exact hus e4
              · exact hut e4
            rcases hw'.eq_or_lt with rfl | hlt'
            · have e5 : P.curve r w = P.curve s w := by
                rcases Sym2.mem_iff.1 hr with rfl | rfl
                · rfl
                · exact e'.symm
              rcases P.eq_or_eq hst e' (e3.trans e5) with h5 | h5
              · exact hus h5
              · exact hut h5
            · exact hcl w hw (hlt'.trans hhz).le hlt'.ne u r hur e3
        rw [h4 s (Sym2.mem_mk_left s t), h4 t (Sym2.mem_mk_right s t), e']
    have hu' : ∀ u, y ≤ u → u ≤ z → P.curve s u = P.curve t u → u = h := fun u hy hz e3 =>
      (hu u _ hy hz (Or.inl ⟨s, t, hst, e3, rfl⟩)).1
    rcases (hcl y le_rfl (hyh.trans hhz).le hyh.ne s t hst).lt_or_gt with hlt | hlt
    · exact key hst e' h1 hu' hlt
    · rw [Sym2.eq_swap] at h1 ⊢
      exact key hst.symm e'.symm h1 (fun u hy hz e3 => hu' u hy hz e3.symm) hlt
  · -- a dot
    have hr : P.row z = P.row y := by
      refine hz.eq (hy.congr fun u v => ?_)
      rcases eq_or_ne u v with rfl | huv
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · refine h1 u v fun e' => huv ?_
        rcases Sym2.eq_iff.1 e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rw [hr]
    have := Draws.dot (lam := lam) (i := P.label) (P.row y) ((P.row y).order.symm a)
    rw [Equiv.apply_symm_apply] at this
    exact ⟨_, this⟩

/-- Above a height without crossings and dots, a picture is read as a run. -/
theorem exists_run_of_forall (L : List (unitInterval × Sym2 (Strand l ν))) (y : unitInterval)
    (hy : ∀ e, ¬ P.HasEvent y e) (hL : L.Pairwise fun p q => p.1 < q.1) (hyL : ∀ p ∈ L, y < p.1)
    (h : ∀ z e, y < z → (P.HasEvent z e ↔ (z, e) ∈ L)) :
    ∃ w : List (Piece lam ν), Run P.label (P.row y) (L.map Prod.snd) w (P.row 1) := by
  have hcl : ∀ z : unitInterval, (∀ e, ¬ P.HasEvent z e) →
      ∀ s t, s ≠ t → P.curve s z ≠ P.curve t z :=
    fun z hz s t hst e => hz _ (Or.inl ⟨s, t, hst, e, rfl⟩)
  induction L generalizing y with
  | nil =>
    have hne : ∀ z, y ≤ z → ∀ e, ¬ P.HasEvent z e := fun z hz e he => by
      rcases hz.eq_or_lt with rfl | hlt
      · exact hy e he
      · exact List.not_mem_nil ((h z e hlt).1 he)
    have e : P.row y = P.row 1 := by
      refine ((fits_row (hcl y hy)).congr fun s t => ?_).eq
        (fits_row (hcl 1 (hne 1 unitInterval.le_one')))
      rcases eq_or_ne s t with rfl | hst
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · exact lt_iff_lt_of_ne unitInterval.le_one' fun u hu _ => hcl u (hne u hu) s t hst
    exact ⟨[], e ▸ Run.nil _⟩
  | cons q L ih =>
    obtain ⟨v, e⟩ := q
    have hv : P.HasEvent v e := (h v e (hyL _ List.mem_cons_self)).2 List.mem_cons_self
    obtain ⟨z, hvz, hz⟩ : ∃ z, v < z ∧ ∀ p ∈ L, z < p.1 := by
      cases L with
      | nil => exact ⟨1, hv.pos_and_lt.2, fun p hp => absurd hp List.not_mem_nil⟩
      | cons p L =>
        obtain ⟨z, h1, h2⟩ := exists_between ((List.pairwise_cons.1 hL).1 p List.mem_cons_self)
        refine ⟨z, h1, fun p' hp' => ?_⟩
        rcases List.mem_cons.1 hp' with rfl | hp'
        · exact h2
        · exact h2.trans ((List.pairwise_cons.1 (List.pairwise_cons.1 hL).2).1 p' hp')
    have hyv : y < v := hyL _ List.mem_cons_self
    have hzL : ∀ u e', y ≤ u → u ≤ z → P.HasEvent u e' → u = v ∧ e' = e := fun u e' hu hu' he => by
      rcases hu.eq_or_lt with rfl | hlt
      · exact absurd he (hy e')
      · rcases List.mem_cons.1 ((h u e' hlt).1 he) with h3 | h3
        · exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
        · exact absurd (hz _ h3) hu'.not_gt
    obtain ⟨p, hp⟩ := exists_draws hyv hvz hv hzL
    obtain ⟨w, hw⟩ := ih z (fun e' he => hvz.ne' (hzL z e' (hyv.trans hvz).le le_rfl he).1)
      (List.pairwise_cons.1 hL).2 hz fun u e' hu => by
        rw [h u e' (hyv.trans (hvz.trans hu)), List.mem_cons, or_iff_right]
        exact fun h3 => (hvz.trans hu).ne' (congrArg Prod.fst h3)
    exact ⟨_, Run.cons hp hw⟩

/-- **Reading a picture.** The crossings and dots of a picture, from the bottom to the top, lead
from the row at the bottom to the row at the top. -/
theorem Reads.exists_run {L : List (unitInterval × Sym2 (Strand l ν))} (h : P.Reads L) :
    ∃ w : List (Piece lam ν), Run P.label (P.row 0) (L.map Prod.snd) w (P.row 1) :=
  exists_run_of_forall L 0 (fun _ he => lt_irrefl _ he.pos_and_lt.1) h.1
    (fun p hp => ((h.2 p.1 p.2).2 hp).pos_and_lt.1) fun z e _ => h.2 z e

end StendhalPicture

end KLR
