import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Quasicategory

/-!
# Filling boundaries in the differential graded nerve

Two simplices with the same faces but one differ by a cycle on the whole chain of that face, and a
simplex can be changed by any element on its whole chain at the price of changing one face by the
differential of that element.  So the boundary of a simplex of dimension `n + 3` fills as soon as
the complex of morphisms from its first to its last vertex is exact in degree `n + 1`.

## Main results

* `InfinityCat.exists_boundary_filler_dgNerve`
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

namespace DGNerve

open EnrichedDGCategory Horn

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {N : ℕ}

/-- A strict chain with as many interior entries as there are inner vertices is the whole
chain. -/
theorem eq_innerVertices_of_isStrictChain {i j : Fin (N + 3)} {c : Fin (N + 1) → Fin (N + 3)}
    (h : IsStrictChain i j c) : i = 0 ∧ j = Fin.last (N + 2) ∧ c = innerVertices N := by
  have hc : ∀ t, ∃ s, innerVertices N s = c t := fun t =>
    exists_innerVertices _ ((Fin.zero_le i).trans_lt (h.left_lt t)).ne'
      ((h.lt_right t).trans_le (Fin.le_last j)).ne
  choose s hs using hc
  have hinj : Function.Injective s := fun a b hab =>
    h.strictMono.injective (by rw [← hs a, ← hs b, hab])
  have hsurj : Function.Surjective s := Finite.injective_iff_surjective.1 hinj
  obtain rfl : c = innerVertices N := by
    refine (h.strictMono.range_inj (strictMono_innerVertices N)).1 ?_
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun t => ⟨s t, hs t⟩)
      (Set.range_subset_iff.2 fun t => ?_)
    obtain ⟨a, rfl⟩ := hsurj t
    exact ⟨a, (hs a).symm⟩
  refine ⟨?_, ?_, rfl⟩
  · have := h.left_lt 0
    exact Fin.ext (by simp [innerVertices, Fin.lt_def] at this ⊢; omega)
  · have := h.lt_right (Fin.last N)
    exact Fin.ext (by simp [innerVertices, Fin.lt_def] at this ⊢; have := j.isLt; omega)

namespace Simplex

section Extra

variable {X : Fin (N + 3) → C} (J : Fin (N + 1))
  (y : (hom (k := k) (X 0) (X (Fin.last (N + 2)))).X ((N + 1 : ℕ) : ℤ))

open Classical in
/-- The change of a simplex by `y`: on the whole chain it is `y`, on the chain that omits the
`J`-th inner vertex the signed differential of `y`, elsewhere zero. -/
def extra (m : ℕ) (i j : Fin (N + 3)) (c : Fin m → Fin (N + 3)) :
    (hom (k := k) (X i) (X j)).X (m : ℤ) :=
  if h : m = N + 1 ∧ i = 0 ∧ j = Fin.last (N + 2) ∧ HEq c (innerVertices N) then
    cast (by obtain ⟨rfl, rfl, rfl, -⟩ := h; rfl) y
  else if h : m = N ∧ i = 0 ∧ j = Fin.last (N + 2) ∧ HEq c (innerVertices N ∘ J.succAbove) then
    cast (by obtain ⟨rfl, rfl, rfl, -⟩ := h; rfl)
      (((N + 1 - J : ℕ) : ℤ).negOnePow •
        ((hom (k := k) (X 0) (X (Fin.last (N + 2)))).d ((N + 1 : ℕ) : ℤ) (N : ℤ)).hom y)
  else 0

/-- The change on the whole chain. -/
theorem extra_top : extra J y (N + 1) 0 (Fin.last (N + 2)) (innerVertices N) = y := by
  rw [extra, dif_pos ⟨rfl, rfl, rfl, HEq.rfl⟩, cast_eq]

/-- The change on the chain that omits the chosen inner vertex. -/
theorem extra_omit : extra J y N 0 (Fin.last (N + 2)) (innerVertices N ∘ J.succAbove) =
    ((N + 1 - J : ℕ) : ℤ).negOnePow •
      ((hom (k := k) (X 0) (X (Fin.last (N + 2)))).d ((N + 1 : ℕ) : ℤ) (N : ℤ)).hom y := by
  rw [extra, dif_neg fun h => absurd h.1 (Nat.succ_ne_self N).symm,
    dif_pos ⟨rfl, rfl, rfl, HEq.rfl⟩, cast_eq]

variable {J y}

/-- Away from the two chains there is no change. -/
theorem extra_eq_zero {m : ℕ} {i j : Fin (N + 3)} {c : Fin m → Fin (N + 3)}
    (h₁ : ¬ (m = N + 1 ∧ i = 0 ∧ j = Fin.last (N + 2) ∧ HEq c (innerVertices N)))
    (h₂ : ¬ (m = N ∧ i = 0 ∧ j = Fin.last (N + 2) ∧ HEq c (innerVertices N ∘ J.succAbove))) :
    extra J y m i j c = 0 := by
  rw [extra, dif_neg h₁, dif_neg h₂]

/-- A chain not from the first to the last vertex is not changed. -/
theorem extra_eq_zero_of_ends {m : ℕ} {i j : Fin (N + 3)} {c : Fin m → Fin (N + 3)}
    (h : i ≠ 0 ∨ j ≠ Fin.last (N + 2)) : extra J y m i j c = 0 :=
  extra_eq_zero (fun h' => h.elim (· h'.2.1) (· h'.2.2.1))
    (fun h' => h.elim (· h'.2.1) (· h'.2.2.1))

end Extra

variable (x : Simplex k C (N + 2))

/-- A simplex changed by an element on its whole chain. -/
def addTop (J : Fin (N + 1))
    (y : (hom (k := k) (x.obj 0) (x.obj (Fin.last (N + 2)))).X ((N + 1 : ℕ) : ℤ)) :
    Simplex k C (N + 2) where
  obj := x.obj
  f m i j c h := x.f m i j c h + extra (X := x.obj) J y m i j c
  f_self i c h := by
    rw [extra_eq_zero_of_ends (by
      by_cases hi : i = 0
      · exact Or.inr (hi ▸ Fin.last_pos.ne)
      · exact Or.inl hi), add_zero]
    exact x.f_self i c h
  f_eq_zero m i j c h hn := by
    rw [x.f_eq_zero m i j c h hn, zero_add]
    refine extra_eq_zero ?_ ?_
    · rintro ⟨h', rfl, rfl, e⟩
      obtain rfl : m = N := Nat.succ_injective h'
      obtain rfl := eq_of_heq e
      exact hn ⟨Fin.last_pos, strictMono_innerVertices _,
        fun _ => Fin.pos_of_ne_zero (innerVertices_ne_zero _ _),
        fun _ => innerVertices_lt_last _ _⟩
    · rintro ⟨rfl, rfl, rfl, e⟩
      obtain rfl := eq_of_heq e
      exact hn ⟨Fin.last_pos, (strictMono_innerVertices _).comp (Fin.strictMono_succAbove J),
        fun _ => Fin.pos_of_ne_zero (innerVertices_ne_zero _ _),
        fun _ => innerVertices_lt_last _ _⟩
  d_f_zero i j c h hs := by
    rw [map_add, x.d_f_zero i j c h hs, zero_add]
    by_cases hN : 0 = N ∧ i = 0 ∧ j = Fin.last (N + 2) ∧
        HEq c (innerVertices N ∘ J.succAbove)
    · obtain ⟨rfl, rfl, rfl, e⟩ := hN
      obtain rfl := eq_of_heq e
      rw [extra_omit, Units.smul_def, map_zsmul]
      refine (congrArg _ ?_).trans (smul_zero _)
      exact LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom ((hom (k := k) _ _).d_comp_d _ _ _)) y
    · rw [extra_eq_zero (fun h' => Nat.succ_ne_zero N h'.1.symm) hN, map_zero]
  d_f_succ m i j c h hs := by
    have hpieces : ∀ t : Fin (m + 1),
        x.f (m - t) (c t) j (upperPart c t) (h.upper t) +
          extra (X := x.obj) J y (m - t) (c t) j (upperPart c t) =
            x.f (m - t) (c t) j (upperPart c t) (h.upper t) ∧
        x.f t i (c t) (lowerPart c t) (h.lower t) +
          extra (X := x.obj) J y t i (c t) (lowerPart c t) =
            x.f t i (c t) (lowerPart c t) (h.lower t) := fun t =>
      ⟨by rw [extra_eq_zero_of_ends (Or.inl ((Fin.zero_le i).trans_lt (hs.left_lt t)).ne'),
          add_zero],
        by rw [extra_eq_zero_of_ends (Or.inr ((hs.lt_right t).trans_le (Fin.le_last j)).ne),
          add_zero]⟩
    simp only [(hpieces _).1, (hpieces _).2]
    rw [map_add, x.d_f_succ m i j c h hs]
    simp only [add_sub_right_comm _ (extra (X := x.obj) J y m i j _) _, smul_add,
      Finset.sum_add_distrib]
    congr 1
    by_cases hm : m = N
    · subst hm
      obtain ⟨rfl, rfl, rfl⟩ := eq_innerVertices_of_isStrictChain hs
      rw [extra_top, Finset.sum_eq_single J, extra_omit, smul_smul, Int.units_mul_self, one_smul]
      · intro t _ ht
        rw [extra_eq_zero (fun h' => absurd h'.1 (Nat.succ_ne_self m).symm) fun h' => ?_,
          smul_zero]
        obtain ⟨s, hs'⟩ := Fin.exists_succAbove_eq (x := J) (y := t) (Ne.symm ht)
        have := congrFun (eq_of_heq h'.2.2.2) s
        simp only [Function.comp_apply, hs'] at this
        exact Fin.succAbove_ne J s ((strictMono_innerVertices m).injective this).symm
      · exact fun h' => absurd (Finset.mem_univ J) h'
    · have hm' : m ≠ N + 1 := fun e => by
        have hle := Fintype.card_le_of_injective
          (fun t => (⟨c t - 1, by
            have := (hs.lt_right t).trans_le (Fin.le_last j)
            simp only [Fin.lt_def, Fin.val_last] at this
            omega⟩ : Fin (N + 1))) fun a b hab => by
            have ha : (0 : ℕ) < c a := (Fin.zero_le i).trans_lt (hs.left_lt a)
            have hb : (0 : ℕ) < c b := (Fin.zero_le i).trans_lt (hs.left_lt b)
            refine hs.strictMono.injective (Fin.ext ?_)
            simp only [Fin.mk.injEq] at hab
            omega
        simp only [Fintype.card_fin] at hle
        omega
      rw [Finset.sum_eq_zero fun t _ => by
        rw [extra_eq_zero (fun h' => hm' h'.1) (fun h' => hm h'.1), smul_zero]]
      by_cases hN : m + 1 = N ∧ i = 0 ∧ j = Fin.last (N + 2) ∧
          HEq c (innerVertices N ∘ J.succAbove)
      · obtain ⟨rfl, rfl, rfl, e⟩ := hN
        obtain rfl := eq_of_heq e
        rw [extra_omit, Units.smul_def, map_zsmul]
        refine (congrArg _ ?_).trans (smul_zero _)
        exact LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom ((hom (k := k) _ _).d_comp_d _ _ _)) y
      · rw [extra_eq_zero (fun h' => hm (Nat.succ_injective h'.1)) hN, map_zero]

/-- A chain that misses a vertex is read off from the face opposite that vertex. -/
theorem f_eq_of_map_succAbove {M : ℕ} {x x' : Simplex k C (M + 1)}
    (p : Fin (M + 2))
    (e : x.map (Fin.succAboveOrderEmb p).toOrderHom = x'.map (Fin.succAboveOrderEmb p).toOrderHom)
    {m : ℕ} {i j : Fin (M + 2)} {c : Fin m → Fin (M + 2)} (h : IsChain i j c)
    (hi : i ≠ p) (hj : j ≠ p) (hc : ∀ t, c t ≠ p) :
    HEq (x.f m i j c h) (x'.f m i j c h) := by
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hj
  choose e' he' using fun t => Fin.exists_succAbove_eq (hc t)
  obtain rfl : c = p.succAbove ∘ e' := funext fun t => (he' t).symm
  have hmono := Fin.strictMono_succAbove p
  have h' : IsChain a b e' := ⟨hmono.le_iff_le.1 h.le, fun s t hst => hmono.le_iff_le.1 (h.mono hst),
    fun t => hmono.le_iff_le.1 (h.left_le t), fun t => hmono.le_iff_le.1 (h.le_right t)⟩
  exact f_heq e (m := m) rfl rfl rfl h' h'

end Simplex

/-- Simplices with the same vertices agree when they do on every chain. -/
theorem ext_of_forall {n : ℕ} {x x' : Simplex k C n} (hobj : x.obj = x'.obj)
    (h : ∀ m i j c hc, HEq (x.f m i j c hc) (x'.f m i j c hc)) : x = x' := by
  refine Simplex.ext_of_f hobj ?_
  obtain ⟨X, f, h₁, h₂, h₃, h₄⟩ := x
  obtain ⟨X', f', h₁', h₂', h₃', h₄'⟩ := x'
  obtain rfl : X = X' := hobj
  exact heq_of_eq (funext fun m => funext fun i => funext fun j => funext fun c =>
    funext fun hc => eq_of_heq (h m i j c hc))

/-- The value of a simplex on its whole chain, read between given vertices equal to its own. -/
def chainTopValue (x : Simplex k C (N + 2)) (X : Fin (N + 3) → C) (hX : x.obj = X) :
    (hom (k := k) (X 0) (X (Fin.last (N + 2)))).X ((N + 1 : ℕ) : ℤ) :=
  (x.castObj X hX).f (N + 1) 0 (Fin.last (N + 2)) (innerVertices N) (isChain_mid (N + 1))

/-- A tuple with fewer interior entries than there are inner vertices misses one of them. -/
theorem exists_not_mem {m : ℕ} (hm : m < N + 1) (c : Fin m → Fin (N + 3)) :
    ∃ s : Fin (N + 1), ∀ t, c t ≠ innerVertices N s := by
  by_contra h
  simp only [not_exists, not_forall, not_not] at h
  choose t ht using h
  have := Fintype.card_le_of_injective t fun a b e =>
    (strictMono_innerVertices N).injective (((ht a).symm.trans (congrArg c e)).trans (ht b))
  simp only [Fintype.card_fin] at this
  omega

/-- Two simplices with the same faces differ by a cycle on the whole chain. -/
theorem d_sub_top_eq_zero {x x' : Simplex k C (N + 2)} (hobj : x'.obj = x.obj)
    (he : ∀ p, x.map (Fin.succAboveOrderEmb p).toOrderHom =
      x'.map (Fin.succAboveOrderEmb p).toOrderHom) :
    ((hom (k := k) (x.obj 0) (x.obj (Fin.last (N + 2)))).d ((N + 1 : ℕ) : ℤ) (N : ℤ)).hom
      (chainTopValue x' x.obj hobj - chainTopValue x x.obj rfl) = 0 := by
  have hc : IsChain (0 : Fin (N + 3)) (Fin.last (N + 2)) (innerVertices N) := isChain_mid (N + 1)
  have hs : IsStrictChain (0 : Fin (N + 3)) (Fin.last (N + 2)) (innerVertices N) :=
    ⟨Fin.last_pos, strictMono_innerVertices _,
      fun _ => Fin.pos_of_ne_zero (innerVertices_ne_zero _ _),
      fun _ => innerVertices_lt_last _ _⟩
  have key : ∀ p {m : ℕ} {i j : Fin (N + 3)} {c : Fin m → Fin (N + 3)} (h : IsChain i j c),
      i ≠ p → j ≠ p → (∀ t, c t ≠ p) →
        x.f m i j c h = (x'.castObj x.obj hobj).f m i j c h :=
    fun p m i j c h h₁ h₂ h₃ => eq_of_heq (Simplex.f_eq_of_map_succAbove (x := x)
      (x' := x'.castObj x.obj hobj) p (by rw [Simplex.castObj_eq]; exact he p) h h₁ h₂ h₃)
  rw [map_sub, sub_eq_zero]
  refine ((x'.castObj x.obj hobj).d_f_succ N _ _ _ hc hs).trans
    (Eq.trans ?_ (x.d_f_succ N _ _ _ hc hs).symm)
  refine Finset.sum_congr rfl fun t _ => congrArg _ (congrArg₂ (· - ·) ?_ ?_)
  · exact (key (innerVertices N t) (hc.delete t) (innerVertices_ne_zero _ _).symm
      (innerVertices_lt_last _ _).ne' fun s h => Fin.succAbove_ne t s
        ((strictMono_innerVertices N).injective h)).symm
  · exact congrArg₂
      (fun a b => comp (k := k) ((N - t : ℕ) : ℤ) ((t : ℕ) : ℤ) (N : ℤ) (by omega) a b)
      (key 0 (hc.upper t) (innerVertices_ne_zero _ _) Fin.last_pos.ne'
        fun _ => innerVertices_ne_zero _ _).symm
      (key (Fin.last (N + 2)) (hc.lower t) Fin.last_pos.ne (innerVertices_lt_last _ _).ne
        fun _ => (innerVertices_lt_last _ _).ne).symm

/-- A simplex of dimension `N + 3` can be changed to have a prescribed first inner face with the
same boundary, when the complex of morphisms from its first to its last vertex is exact in degree
`N + 1`. -/
theorem exists_changed_face (x : Simplex k C (N + 3)) (z : Simplex k C (N + 2))
    (hobj : z.obj = (x.map (Fin.succAboveOrderEmb 1).toOrderHom).obj)
    (he : ∀ q, (x.map (Fin.succAboveOrderEmb 1).toOrderHom).map
      (Fin.succAboveOrderEmb q).toOrderHom = z.map (Fin.succAboveOrderEmb q).toOrderHom)
    (hH : ∀ e : (hom (k := k) (x.obj 0) (x.obj (Fin.last (N + 3)))).X ((N + 1 : ℕ) : ℤ),
      ((hom (k := k) (x.obj 0) (x.obj (Fin.last (N + 3)))).d ((N + 1 : ℕ) : ℤ) (N : ℤ)).hom e = 0 →
      ∃ y, ((hom (k := k) (x.obj 0) (x.obj (Fin.last (N + 3)))).d ((N + 1 + 1 : ℕ) : ℤ)
        ((N + 1 : ℕ) : ℤ)).hom y = e) :
    ∃ x' : Simplex k C (N + 3), x'.map (Fin.succAboveOrderEmb 1).toOrderHom = z ∧
      ∀ p : Fin (N + 4), p ≠ 1 → x'.map (Fin.succAboveOrderEmb p).toOrderHom =
        x.map (Fin.succAboveOrderEmb p).toOrderHom := by
  set δ : Fin (N + 3) →o Fin (N + 4) := (Fin.succAboveOrderEmb 1).toOrderHom with hδ
  have h0 : δ 0 = 0 := rfl
  have h1 : (1 : Fin (N + 4)) = innerVertices (N + 1) 0 := rfl
  have hlast : δ (Fin.last (N + 2)) = Fin.last (N + 3) := by
    refine Fin.ext ?_
    simp [hδ, Fin.succAbove, Fin.lt_def]
  have hmid : δ ∘ innerVertices N = innerVertices (N + 1) ∘ (0 : Fin (N + 2)).succAbove := by
    funext t
    refine Fin.ext ?_
    simp [hδ, innerVertices, Fin.succAbove, Fin.lt_def]
  have main : ∀ (a b : Fin (N + 4)) (c : Fin (N + 1) → Fin (N + 4)) (hc : IsChain a b c)
      (v : (hom (k := k) (x.obj a) (x.obj b)).X ((N + 1 : ℕ) : ℤ)),
      a = 0 → b = Fin.last (N + 3) → c = innerVertices (N + 1) ∘ (0 : Fin (N + 2)).succAbove →
      ((hom (k := k) (x.obj a) (x.obj b)).d ((N + 1 : ℕ) : ℤ) (N : ℤ)).hom
        (v - x.f (N + 1) a b c hc) = 0 →
      ∃ y : (hom (k := k) (x.obj 0) (x.obj (Fin.last (N + 3)))).X ((N + 1 + 1 : ℕ) : ℤ),
        (x.addTop (N := N + 1) 0 y).f (N + 1) a b c hc = v := by
    rintro a b c hc v rfl rfl rfl hv
    obtain ⟨y, hy⟩ := hH (((N + 1 + 1 - (0 : Fin (N + 2)) : ℕ) : ℤ).negOnePow •
      (v - x.f (N + 1) _ _ _ hc)) (by rw [Units.smul_def, map_zsmul, hv, smul_zero])
    refine ⟨y, ?_⟩
    show x.f (N + 1) _ _ _ hc + Simplex.extra (X := x.obj) 0 y _ _ _ _ = v
    rw [Simplex.extra_omit, hy, smul_smul, Int.units_mul_self, one_smul, add_sub_cancel]
  obtain ⟨y, hy⟩ := main (δ 0) (δ (Fin.last (N + 2))) (δ ∘ innerVertices N)
    ((isChain_mid (N + 1)).map δ) (chainTopValue z (x.map δ).obj hobj) h0 hlast hmid
    (d_sub_top_eq_zero (x := x.map δ) hobj he)
  refine ⟨x.addTop (N := N + 1) 0 y, ext_of_forall hobj.symm fun m i j c hc => ?_,
    fun p hp => ext_of_forall rfl fun m i j c hc => heq_of_eq ?_⟩
  · have key : ∀ q, i ≠ q → j ≠ q → (∀ t, c t ≠ q) →
        HEq ((x.addTop (N := N + 1) 0 y).f m (δ i) (δ j) (δ ∘ c) (hc.map δ)) (z.f m i j c hc) :=
      fun q hi hj hq => by
        show HEq (x.f m (δ i) (δ j) (δ ∘ c) (hc.map δ) +
          Simplex.extra (X := x.obj) 0 y m (δ i) (δ j) (δ ∘ c)) (z.f m i j c hc)
        rw [Simplex.extra_eq_zero ?_ ?_, add_zero]
        · exact Simplex.f_eq_of_map_succAbove (x := x.map δ) (x' := z) q (he q) hc hi hj hq
        · rintro ⟨rfl, -, -, e⟩
          obtain ⟨t, ht⟩ : ∃ t, (δ ∘ c) t = 1 := ⟨0, by rw [eq_of_heq e]; exact h1.symm⟩
          exact Fin.succAbove_ne 1 (c t) ht
        · rintro ⟨rfl, h₂, h₃, e⟩
          have h₂' : i = 0 := Fin.succAbove_right_injective (h₂.trans h0.symm)
          have h₃' : j = Fin.last (N + 2) := Fin.succAbove_right_injective (h₃.trans hlast.symm)
          obtain rfl : c = innerVertices N := funext fun t =>
            Fin.succAbove_right_injective
              ((congrFun (eq_of_heq e) t).trans (congrFun hmid t).symm)
          obtain ⟨s, rfl⟩ := exists_innerVertices q (h₂' ▸ hi).symm (h₃' ▸ hj).symm
          exact hq s rfl
    cases m with
    | zero =>
      obtain ⟨q, hi, hj⟩ := Horn.exists_ne_ne i j
      exact key q hi.symm hj.symm fun t => t.elim0
    | succ m =>
      by_cases hs : IsStrictChain i j c
      · by_cases hm : m + 1 < N + 1
        · obtain ⟨s, hs'⟩ := exists_not_mem hm c
          by_cases hi : i = innerVertices N s
          · exact key 0 (hi ▸ innerVertices_ne_zero _ _)
              ((Fin.zero_le i).trans_lt hs.lt).ne' fun t => ((Fin.zero_le i).trans_lt
                (hs.left_lt t)).ne'
          by_cases hj : j = innerVertices N s
          · exact key (Fin.last _) (hs.lt.trans_le (Fin.le_last j)).ne
              (hj ▸ (innerVertices_lt_last _ _).ne) fun t =>
                ((hs.lt_right t).trans_le (Fin.le_last j)).ne
          exact key (innerVertices N s) hi hj hs'
        · obtain rfl : m = N := by
            have hle := Fintype.card_le_of_injective
              (fun t => (⟨c t - 1, by
                have := (hs.lt_right t).trans_le (Fin.le_last j)
                simp only [Fin.lt_def, Fin.val_last] at this
                omega⟩ : Fin (N + 1))) fun a b hab => by
                have ha : (0 : ℕ) < c a := (Fin.zero_le i).trans_lt (hs.left_lt a)
                have hb : (0 : ℕ) < c b := (Fin.zero_le i).trans_lt (hs.left_lt b)
                refine hs.strictMono.injective (Fin.ext ?_)
                simp only [Fin.mk.injEq] at hab
                omega
            simp only [Fintype.card_fin] at hle
            omega
          obtain ⟨rfl, rfl, rfl⟩ := eq_innerVertices_of_isStrictChain hs
          exact (heq_of_eq hy).trans (Simplex.f_heq (z.castObj_eq _ hobj) rfl rfl rfl _ _)
      · refine HEq.trans (heq_of_eq ((((x.addTop (N := N + 1) 0 y).map δ).f_eq_zero m i j c hc
          hs))) (HEq.trans ?_ (heq_of_eq (z.f_eq_zero m i j c hc hs).symm))
        rw [show z.obj i = (x.map δ).obj i from congrFun hobj i,
          show z.obj j = (x.map δ).obj j from congrFun hobj j]
        rfl
  · show x.f m _ _ _ _ + Simplex.extra (X := x.obj) 0 y m _ _ _ = x.f m _ _ _ _
    rw [Simplex.extra_eq_zero ?_ ?_, add_zero] <;>
    · rintro ⟨rfl, h₂, h₃, e⟩
      have hp0 : p ≠ 0 := fun h => Fin.succAbove_ne p i (h₂.trans h.symm)
      have hp1 : p ≠ Fin.last (N + 3) := fun h => Fin.succAbove_ne p j (h₃.trans h.symm)
      obtain ⟨s, rfl⟩ := exists_innerVertices p hp0 hp1
      first
        | exact Fin.succAbove_ne _ (c s) (congrFun (eq_of_heq e) s)
        | (obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq (x := s) (y := (0 : Fin (N + 2)))
            (fun h => hp (by rw [h]; rfl))
           exact Fin.succAbove_ne _ (c r) (congrFun (eq_of_heq e) r))

end DGNerve

open DGNerve in
/-- The boundary of a simplex of dimension `n + 3` in the differential graded nerve fills when
the complexes of morphisms between its vertices are exact in degree `n + 1`. -/
theorem exists_boundary_filler_dgNerve (k : Type w) [CommRing k] {C : Type u}
    [EnrichedDGCategory.{v} k C] (n : ℕ)
    (β : (∂Δ[n + 3] : SSet.{max u v}) ⟶ dgNerve k C)
    (hH : ∀ a b : Fin (n + 4), ∀ e : (EnrichedDGCategory.hom (k := k)
        ((β.app _ (boundaryVertex (n + 2) a)).obj 0)
        ((β.app _ (boundaryVertex (n + 2) b)).obj 0)).X ((n + 1 : ℕ) : ℤ),
      ((EnrichedDGCategory.hom (k := k) _ _).d ((n + 1 : ℕ) : ℤ) (n : ℤ)).hom e = 0 →
      ∃ y, ((EnrichedDGCategory.hom (k := k) _ _).d ((n + 1 + 1 : ℕ) : ℤ)
        ((n + 1 : ℕ) : ℤ)).hom y = e) :
    ∃ τ : (Δ[n + 3] : SSet.{max u v}) ⟶ dgNerve k C, ∂Δ[n + 3].ι ≫ τ = β := by
  have hle : Λ[n + 3, 1] ≤ (∂Δ[n + 3] : (Δ[n + 3] : SSet.{max u v}).Subcomplex) := by
    rw [horn_eq_iSup, iSup_le_iff]
    exact fun i => face_singleton_compl_le_boundary _
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (S := dgNerve k C) (n := n + 3) (i := 1)
    (by simp) (by simp [Fin.lt_def])
    (Subcomplex.homOfLE hle ≫ β)
  let x : Simplex k C (n + 3) := SSet.yonedaEquiv σ
  let z : Simplex k C (n + 2) := SSet.yonedaEquiv (boundary.ι 1 ≫ β)
  have hface : ∀ p : Fin (n + 4), p ≠ 1 →
      x.map (Fin.succAboveOrderEmb p).toOrderHom = SSet.yonedaEquiv (boundary.ι p ≫ β) := by
    intro p hp
    show (dgNerve k C).δ p (SSet.yonedaEquiv σ) = _
    rw [← yonedaEquiv_δ_comp]
    refine congrArg SSet.yonedaEquiv ?_
    exact congrArg (fun φ => horn.ι 1 p hp ≫ φ) hσ.symm
  have hvert : x.obj = fun a => (β.app _ (boundaryVertex (n + 2) a)).obj 0 := by
    funext a
    have hmem : stdSimplex.obj₀Equiv.symm a ∈ (Λ[n + 3, 1] : (Δ[n + 3] : SSet.{max u v}).Subcomplex).obj
        (op ⦋0⦌) := by rw [horn_obj_zero]; trivial
    refine Eq.trans ?_ (congrArg (fun (w : Simplex k C 0) => w.obj 0)
      (ConcreteCategory.congr_hom (congr_app hσ (op ⦋0⦌)) ⟨_, hmem⟩)).symm
    exact congrArg (fun (w : Simplex k C 0) => w.obj 0) (ConcreteCategory.congr_hom
      (σ.naturality (SimplexCategory.const ⦋0⦌ ⦋n + 3⦌ a).op)
      (stdSimplex.objEquiv.symm (𝟙 _))).symm
  obtain ⟨x', hx₁, hx₂⟩ : ∃ x' : Simplex k C (n + 3),
      x'.map (Fin.succAboveOrderEmb 1).toOrderHom = z ∧ ∀ p : Fin (n + 4), p ≠ 1 →
        x'.map (Fin.succAboveOrderEmb p).toOrderHom =
          x.map (Fin.succAboveOrderEmb p).toOrderHom := by
    refine exists_changed_face x z ?_ ?_ ?_
    · funext a
      refine Eq.trans ?_ (congrFun hvert ((1 : Fin (n + 4)).succAbove a)).symm
      show (SSet.yonedaEquiv (boundary.ι 1 ≫ β)).obj a = _
      rw [← boundary_ι_app_vertex]
      exact congrArg (fun (w : Simplex k C 0) => w.obj 0) (ConcreteCategory.congr_hom
        ((boundary.ι 1 ≫ β).naturality (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a).op)
        (stdSimplex.objEquiv.symm (𝟙 _))).symm
    · intro q
      let θ : ⦋n + 1⦌ ⟶ ⦋n + 3⦌ := SimplexCategory.δ q ≫ SimplexCategory.δ (1 : Fin (n + 4))
      have hmem : stdSimplex.objEquiv.symm θ ∈
          (Λ[n + 3, 1] : (Δ[n + 3] : SSet.{max u v}).Subcomplex).obj (op ⦋n + 1⦌) :=
        (mem_horn_iff_notMem_range _ _).2 ⟨(1 : Fin (n + 4)).succAbove q, Fin.succAbove_ne 1 q,
          fun ⟨a, ha⟩ => Fin.succAbove_ne q a (Fin.succAbove_right_injective ha)⟩
      refine ((ConcreteCategory.congr_hom (σ.naturality θ.op)
        (stdSimplex.objEquiv.symm (𝟙 _))).symm.trans
        (ConcreteCategory.congr_hom (congr_app hσ _) ⟨_, hmem⟩).symm).trans ?_
      exact ConcreteCategory.congr_hom ((boundary.ι 1 ≫ β).naturality (SimplexCategory.δ q).op)
        (stdSimplex.objEquiv.symm (𝟙 _))
    · rw [hvert]
      exact hH 0 (Fin.last (n + 3))
  refine ⟨SSet.yonedaEquiv.symm x', (boundary_ι_comp_eq_iff β _).2 fun p => ?_⟩
  refine (congrArg ((dgNerve k C).δ p) (Equiv.apply_symm_apply _ x')).trans ?_
  by_cases hp : p = 1
  · subst hp; exact hx₁
  · exact (hx₂ p hp).trans (hface p hp)

end InfinityCat
