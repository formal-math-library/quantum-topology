import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.DiagramLegs

/-!
# Twisted differentials

An endomorphism `D` of degree `-1` of an object twists the differential of the morphisms into it:
`x` goes to `d x + D ∘ x`.  For a cycle `D` twisting twice is composition with `D ∘ D`, and values
that satisfy the nerve's equations for the twisted differential have twisted prescriptions zero.

## Main definitions and results

* `InfinityCat.DGNerve.twist`, `InfinityCat.DGNerve.TwistEq`.
* `InfinityCat.DGNerve.twist_twist`, `InfinityCat.DGNerve.twist_rhs_eq_zero`.
* `InfinityCat.DGNerve.comp_comp_leg_eq_zero`: the square of the twist annihilates legs that
  satisfy their twisted equations.
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {U V W : C}

/-- The differential twisted by `D`. -/
def twist (D : (hom (k := k) V V).X (-1)) (p p' : ℤ) (h : -1 + p = p')
    (x : (hom (k := k) U V).X p) : (hom (k := k) U V).X p' :=
  ((hom (k := k) U V).d p p').hom x + comp (k := k) (-1) p p' h D x

/-- A twisted differential is additive. -/
theorem twist_sum (D : (hom (k := k) V V).X (-1)) (p p' : ℤ) (h : -1 + p = p') {ι : Type}
    (s : Finset ι) (x : ι → (hom (k := k) U V).X p) :
    twist D p p' h (∑ t ∈ s, x t) = ∑ t ∈ s, twist D p p' h (x t) := by
  simp only [twist, map_sum, Finset.sum_add_distrib]

/-- A twisted differential is linear over signs. -/
theorem twist_smul_sub (D : (hom (k := k) V V).X (-1)) (p p' : ℤ) (h : -1 + p = p') (ε : ℤˣ)
    (x y : (hom (k := k) U V).X p) :
    twist D p p' h (ε • (x - y)) = ε • (twist D p p' h x - twist D p p' h y) := by
  simp only [twist, Units.smul_def, map_zsmul, map_sub]
  rw [← smul_add]
  congr 1
  abel

/-- The twisted differential of zero is zero. -/
theorem twist_zero (D : (hom (k := k) V V).X (-1)) (p p' : ℤ) (h : -1 + p = p') :
    twist D p p' h (0 : (hom (k := k) U V).X p) = 0 := by
  simp [twist]

/-- The Leibniz rule for a twisted differential. -/
theorem twist_comp (D : (hom (k := k) V V).X (-1)) (p q n p' q' n' : ℤ) (h : p + q = n)
    (hp : p' + 1 = p) (hq : q' + 1 = q) (hn : n' + 1 = n) (u : (hom (k := k) W V).X p)
    (l : (hom (k := k) U W).X q) :
    twist D n n' (by omega) (comp (k := k) p q n h u l) =
      comp (k := k) p' q n' (by omega) (twist D p p' (by omega) u) l +
        p.negOnePow • comp (k := k) p q' n' (by omega) u (((hom (k := k) U W).d q q').hom l) := by
  simp only [twist]
  rw [leibniz (k := k) p q n p' q' n' h hp hq hn, map_add, LinearMap.add_apply,
    EnrichedDGCategory.assoc (k := k) (-1) p q p' n n' (by omega) (by omega) h (by omega) D u l]
  abel

/-- Twisting twice by a cycle is composition with its square. -/
theorem twist_twist {D : (hom (k := k) V V).X (-1)}
    (hD : ((hom (k := k) V V).d (-1) (-2)).hom D = 0) (p p' p'' : ℤ) (h : -1 + p = p')
    (h' : -1 + p' = p'') (x : (hom (k := k) U V).X p) :
    twist D p' p'' h' (twist D p p' h x) =
      comp (k := k) (-2) p p'' (by omega) (comp (k := k) (-1) (-1) (-2) (by norm_num) D D) x := by
  simp only [twist, map_add]
  have hdd : ((hom (k := k) U V).d p' p'').hom (((hom (k := k) U V).d p p').hom x) = 0 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((hom (k := k) U V).d_comp_d p p' p'')) x
  rw [hdd, zero_add, leibniz (k := k) (-1) p p' (-2) p' p'' h (by norm_num) (by omega) (by omega),
    hD, map_zero, LinearMap.zero_apply, zero_add, Int.negOnePow_neg, Int.negOnePow_one,
    Units.neg_smul, one_smul,
    EnrichedDGCategory.assoc (k := k) (-1) (-1) p (-2) p' p'' (by norm_num) (by omega) h h' D D x]
  abel

section Family

variable {N : ℕ} {X : Fin (N + 1) → C}
  {g : ∀ (m : ℕ) (i j : Fin (N + 1)), (Fin m → Fin (N + 1)) →
    (hom (k := k) (X i) (X j)).X (m : ℤ)} {i j : Fin (N + 1)}

/-- The value on a tuple satisfies its equation for the twisted differential. -/
def TwistEq (g : ∀ (m : ℕ) (i j : Fin (N + 1)), (Fin m → Fin (N + 1)) →
      (hom (k := k) (X i) (X j)).X (m : ℤ)) (D : (hom (k := k) (X j) (X j)).X (-1)) :
    ∀ (m : ℕ) (_ : Fin (N + 1)), (Fin m → Fin (N + 1)) → Prop := fun m =>
  match m with
  | 0 => fun i c => twist D ((0 : ℕ) : ℤ) (-1) (by simp) (g 0 i j c) = 0
  | m + 1 => fun i c => twist D ((m + 1 : ℕ) : ℤ) (m : ℤ) (by omega) (g (m + 1) i j c) = rhs g m i j c

variable {D : (hom (k := k) (X j) (X j)).X (-1)}

/-- The twisted differential of a composite of two pieces on which the equations hold. -/
theorem twist_two_eq {p q L : ℕ} (h : p + q = L + 1) {v : Fin (N + 1)}
    (u : Fin p → Fin (N + 1)) (l : Fin q → Fin (N + 1)) (hu : TwistEq g D p v u)
    (hl : BoundaryEq g q i v l) :
    twist D ((L + 1 : ℕ) : ℤ) (L : ℤ) (by omega) (two g h i v j u l) =
      twoExpansion g h i v j u l := by
  obtain _ | p := p <;> obtain _ | q := q
  · omega
  · obtain rfl : q = L := by omega
    refine (twist_comp D _ _ _ (-1) (q : ℤ) _ _ (by norm_num) (by simp) (by simp) _ _).trans ?_
    rw [show twist D ((0 : ℕ) : ℤ) (-1) (by simp) (g 0 v j u) = 0 from hu,
      show ((hom (k := k) (X i) (X v)).d ((q + 1 : ℕ) : ℤ) (q : ℤ)).hom (g (q + 1) i v l) =
        rhs g q i v l from hl, map_zero, LinearMap.zero_apply, zero_add, twoExpansion_zero_left,
      show (((0 : ℕ) : ℤ)).negOnePow = 1 from rfl, one_smul]
  · obtain rfl : p = L := by omega
    refine (twist_comp D _ _ _ (p : ℤ) (-1) _ _ (by simp) (by norm_num) (by simp) _ _).trans ?_
    rw [show ((hom (k := k) (X i) (X v)).d ((0 : ℕ) : ℤ) (-1)).hom (g 0 i v l) = 0 from hl,
      show twist D ((p + 1 : ℕ) : ℤ) (p : ℤ) (by omega) (g (p + 1) v j u) =
        rhs g p v j u from hu, map_zero, smul_zero, add_zero, twoExpansion_zero_right]
  · refine (twist_comp D _ _ _ (p : ℤ) (q : ℤ) _ _ (by simp) (by simp) (by simp) _ _).trans ?_
    rw [show twist D ((p + 1 : ℕ) : ℤ) (p : ℤ) (by omega) (g (p + 1) v j u) =
        rhs g p v j u from hu,
      show ((hom (k := k) (X i) (X v)).d ((q + 1 : ℕ) : ℤ) (q : ℤ)).hom (g (q + 1) i v l) =
        rhs g q i v l from hl, twoExpansion_succ]

/-- The prescription has twisted differential zero once the twisted equations hold on the
tuples with one entry omitted and on the upper pieces, and the equations on the lower ones. -/
theorem twist_rhs_eq_zero {m : ℕ} (c : Fin (m + 1) → Fin (N + 1))
    (hdel : ∀ t : Fin (m + 1), TwistEq g D m i (c ∘ t.succAbove))
    (hu : ∀ t : Fin (m + 1), TwistEq g D (m - t) (c t) (upperPiece c t))
    (hl : ∀ t : Fin (m + 1), BoundaryEq g (t : ℕ) i (c t) (lowerPiece c t))
    (p : ℤ) (hp : -1 + (m : ℤ) = p) : twist D (m : ℤ) p hp (rhs g m i j c) = 0 := by
  cases m with
  | zero =>
    obtain rfl : p = -1 := by simpa using hp.symm
    have h0 : twist D ((0 : ℕ) : ℤ) (-1) hp (g 0 i j (c ∘ (0 : Fin 1).succAbove)) = 0 := hdel 0
    have hu' : twist D ((0 : ℕ) : ℤ) (-1) hp (g 0 (c 0) j (upperPiece c 0)) = 0 := hu 0
    have hl' : ((hom (k := k) (X i) (X (c 0))).d ((0 : ℕ) : ℤ) (-1)).hom
        (g 0 i (c 0) (lowerPiece c 0)) = 0 := hl 0
    have htwo : twist D ((0 : ℕ) : ℤ) (-1) hp (two g (show 0 + 0 = 0 from rfl) i (c 0) j
        (upperPiece c 0) (lowerPiece c 0)) = 0 := by
      refine (twist_comp D _ _ _ (-1) (-1) _ _ (by norm_num) (by norm_num) (by norm_num) _ _).trans ?_
      erw [hu', hl']
      simp
    unfold rhs
    rw [Fin.sum_univ_one, twist_smul_sub, h0]
    erw [htwo]
    simp
  | succ m =>
    obtain rfl : p = (m : ℤ) := by omega
    refine Eq.trans ?_ (sum_rhs_sub_twoExpansion_eq_zero g i j c)
    unfold rhs
    rw [twist_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [twist_smul_sub]
    refine congrArg _ (congrArg₂ (· - ·) ?_ ?_)
    · exact hdel t
    · exact twist_two_eq (g := g) _ _ _ (hu t) (hl t)

end Family

section Pullback

variable {N M : ℕ} {X : Fin (N + 1) → C} {Y : Fin (M + 1) → C}
  {g : ∀ (m : ℕ) (i j : Fin (N + 1)), (Fin m → Fin (N + 1)) →
    (hom (k := k) (X i) (X j)).X (m : ℤ)}
  {f : ∀ (m : ℕ) (i j : Fin (M + 1)), (Fin m → Fin (M + 1)) →
    (hom (k := k) (Y i) (Y j)).X (m : ℤ)}
  (α : Fin (M + 1) → Fin (N + 1)) (hobj : ∀ a, Y a = X (α a))
  (hval : ∀ (m : ℕ) (i j : Fin (M + 1)) (c : Fin m → Fin (M + 1)), IsChain i j c →
    HEq (g m (α i) (α j) (α ∘ c)) (f m i j c))
include hobj hval

/-- The twisted equations for corresponding families correspond. -/
theorem twistEq_pullback {m : ℕ} {i j : Fin (M + 1)} {c : Fin m → Fin (M + 1)}
    (h : IsChain i j c) {D : (hom (k := k) (X (α j)) (X (α j))).X (-1)}
    {E : (hom (k := k) (Y j) (Y j)).X (-1)} (hDE : HEq D E) :
    TwistEq g D m (α i) (α ∘ c) ↔ TwistEq f E m i c := by
  have hr := fun m' i' j' c' h' =>
    rhs_pullback (g := g) (f := f) α hobj (S := fun _ => True) (fun a b e l hc _ => hval a b e l hc)
      (m := m') (i := i') (j := j') (c := c') h' trivial fun _ => trivial
  obtain rfl : Y = fun a => X (α a) := funext hobj
  obtain rfl := eq_of_heq hDE
  have e := eq_of_heq (hval m i j c h)
  cases m with
  | zero => simp only [TwistEq, e]
  | succ m => simp only [TwistEq, e, eq_of_heq (hr m i j c h)]

end Pullback

variable {K : SSet.{max u v}} {q : K ⟶ dgNerve k C} {T : C}
  {L : ∀ (a : ℕ) (κ : K _⦋a⦌), (hom (k := k) ((q.app (op ⦋a⦌) κ).obj 0) T).X (a : ℤ)}

/-- An endomorphism of the apex as one of the last vertex of the enlarged simplex. -/
def topEnd (D : (hom (k := k) T T).X (-1)) {a : ℕ} (x : Simplex k C a) :
    (hom (k := k) (topObj T x (Fin.last _)) (topObj T x (Fin.last _))).X (-1) :=
  cast (congrArg (fun U => ((hom (k := k) U U).X (-1) : Type v)) (topObj_last T x).symm) D

/-- The square of the twist annihilates legs that satisfy their twisted equations. -/
theorem comp_comp_leg_eq_zero {D : (hom (k := k) T T).X (-1)}
    (hD : ((hom (k := k) T T).d (-1) (-2)).hom D = 0)
    (heq : ∀ (a : ℕ) (κ : K _⦋a⦌), TwistEq (coneValue q L κ) (topEnd D (q.app (op ⦋a⦌) κ)) a 0
      (midChain a))
    (a : ℕ) (κ : K _⦋a⦌) (n : ℤ) (hn : -2 + (a : ℤ) = n) :
    comp (k := k) (-2) a n hn (comp (k := k) (-1) (-1) (-2) (by norm_num) D D) (L a κ) = 0 := by
  have hall : ∀ {m : ℕ} {i : Fin (a + 1 + 1)} {c : Fin m → Fin (a + 1 + 1)},
      IsStrictChain i (Fin.last _) c →
        TwistEq (coneValue q L κ) (topEnd D (q.app (op ⦋a⦌) κ)) m i c := by
    intro m i c hs
    obtain rfl | ⟨i, rfl⟩ := eq_last_or_eq_castSucc i
    · exact absurd hs.lt (lt_irrefl _)
    obtain ⟨e, rfl⟩ := exists_comp_castSucc_eq (c := c) fun ⟨t, ht⟩ => (hs.lt_right t).ne ht
    have he : Monotone e := fun _ _ h => hs.isChain.mono h
    let f := tupleHom i e he hs.isChain.left_le
    obtain ⟨h₀, h₁⟩ := extendLast_tupleHom i e he hs.isChain.left_le
    have key : ∀ (w : Fin (a + 1 + 1)) (E : (hom (k := k) (topObj T (q.app (op ⦋a⦌) κ) w)
        (topObj T (q.app (op ⦋a⦌) κ) w)).X (-1)), w = extendLast f (Fin.last _) → HEq E D →
          TwistEq (coneValue q L κ) E m (extendLast f 0) (extendLast f ∘ midChain m) := by
      rintro _ E rfl hE
      exact (twistEq_pullback (g := coneValue q L κ) (extendLast f)
        (fun w => topObj_extendLast κ f w) (fun _ _ _ _ hc => coneValue_extendLast κ f hc)
        (isChain_midChain m) (hE.trans (cast_heq _ _).symm)).2 (heq m _)
    have := key _ (topEnd D (q.app (op ⦋a⦌) κ)) (extendLast_last f).symm (cast_heq _ _)
    rwa [h₀, h₁] at this
  have hobj := topObj_last T (q.app (op ⦋a⦌) κ)
  have hleg := coneValue_midChain (L := L) κ
  have hDt : HEq (topEnd D (q.app (op ⦋a⦌) κ)) D := cast_heq _ _
  have hU : topObj T (q.app (op ⦋a⦌) κ) 0 = (q.app (op ⦋a⦌) κ).obj 0 :=
    topObj_castSucc T _ 0
  have hDD : ((hom (k := k) (topObj T (q.app (op ⦋a⦌) κ) (Fin.last _)) _).d (-1) (-2)).hom
      (topEnd D (q.app (op ⦋a⦌) κ)) = 0 :=
    eq_of_heq ((d_heq hobj hobj _ _ hDt).trans ((heq_of_eq hD).trans (zero_heq hobj.symm hobj.symm rfl)))
  refine eq_of_heq ((comp_heq hU.symm hobj.symm hobj.symm rfl rfl hn hn
    (comp_heq hobj.symm hobj.symm hobj.symm rfl rfl _ (by norm_num : (-1 : ℤ) + -1 = -2)
      hDt.symm hDt.symm) hleg.symm).trans (HEq.trans ?_ (zero_heq hU hobj rfl)))
  rw [← twist_twist hDD (a : ℤ) ((a : ℤ) - 1) n (by omega) (by omega)]
  refine heq_of_eq ?_
  cases a with
  | zero =>
    have h0 := heq 0 κ
    simp only [TwistEq] at h0
    exact (congrArg _ h0).trans (twist_zero _ _ _ _)
  | succ a =>
    have hstrict : IsStrictChain (0 : Fin (a + 1 + 1 + 1)) (Fin.last _) (midChain (a + 1)) :=
      ⟨Fin.last_pos, fun _ _ h => Fin.mk_lt_mk.2 (Nat.succ_lt_succ h),
        fun _ => Fin.mk_lt_mk.2 (Nat.succ_pos _), fun t => Fin.mk_lt_mk.2 (Nat.succ_lt_succ t.isLt)⟩
    have h0 : twist _ ((a + 1 : ℕ) : ℤ) (a : ℤ) (by omega) _ = _ := heq (a + 1) κ
    have h1 := twist_rhs_eq_zero (g := coneValue q L κ) (D := topEnd D (q.app (op ⦋a + 1⦌) κ))
      (midChain (a + 1)) (fun t => hall (hstrict.delete t)) (fun t => hall (hstrict.upper t))
      (fun t => ?_) n (by omega)
    · rw [← h0] at h1
      have e : ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) := by omega
      have key : ∀ (p : ℤ) (hp : p = (a : ℤ)) (h : -1 + ((a + 1 : ℕ) : ℤ) = p) (h' : -1 + p = n)
          (x : (hom (k := k) (topObj T (q.app (op ⦋a + 1⦌) κ) 0)
            (topObj T (q.app (op ⦋a + 1⦌) κ) (Fin.last _))).X ((a + 1 : ℕ) : ℤ)),
          twist (topEnd D (q.app (op ⦋a + 1⦌) κ)) (a : ℤ) n (by omega)
              (twist (topEnd D (q.app (op ⦋a + 1⦌) κ)) _ (a : ℤ) (by omega) x) = 0 →
            twist (topEnd D (q.app (op ⦋a + 1⦌) κ)) p n h'
              (twist (topEnd D (q.app (op ⦋a + 1⦌) κ)) _ p h x) = 0 := by
        rintro p rfl h h' x hx
        exact hx
      exact key _ e _ _ _ h1
    · obtain ⟨w, hw⟩ : ∃ w : Fin (a + 1 + 1), midChain (a + 1) t = w.castSucc :=
        ⟨t.succ, Fin.ext rfl⟩
      obtain ⟨e, he⟩ := exists_comp_castSucc_eq (c := lowerPiece (midChain (a + 1)) t)
        fun ⟨s, hs⟩ => ((hstrict.lower t).lt_right s).not_ge (hs.symm ▸ Fin.le_last _)
      have hc := (hstrict.lower t).isChain
      rw [← he, hw] at hc ⊢
      exact boundaryEq_coneValue_castSucc κ (i := 0) ⟨hc.le, hc.mono, hc.left_le, hc.le_right⟩

end InfinityCat.DGNerve
