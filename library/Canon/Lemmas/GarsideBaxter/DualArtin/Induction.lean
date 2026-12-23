import Canon.Lemmas.GarsideBaxter.Artin.Hurwitz
import Canon.Lemmas.GarsideBaxter.Artin.PositiveRoot
import Canon.Lemmas.GarsideBaxter.DualArtin.Orbit
import Canon.Lemmas.GarsideBaxter.DualArtin.RootLift
import Canon.Lemmas.GarsideBaxter.NonCrossing.Parabolic

/-!
# Lifts of the factorisations of a Coxeter element

For a word `l` without repeated letters a reflection has the lift of its positive root. Moving the
first letter to the end conjugates the lifts. So in irreducible affine type the lifts of the
reflections of a factorisation of `c = wordProd l` with `l.length` factors exist and multiply to
the product of the generators along `l`: a reflection whose orbit changes sign becomes, in some
such frame, the first letter, and the other factors then factorise a shorter word.

* `GarsideBaxter.IsLift`: the lift of a reflection.
* `GarsideBaxter.HasLifts`: lifts of a list with the product of the generators.
* `GarsideBaxter.hasLifts_of_isIrreducibleAffine`: every factorisation has lifts.
-/

namespace GarsideBaxter

open CoxeterSystem Module

variable {B : Type*} {M : CoxeterMatrix B} [Fintype B] [DecidableEq B]

/-- The product of the Artin generators along a word. -/
def braidLift (M : CoxeterMatrix B) (l : List B) : M.BraidGroup :=
  (l.map M.braidGenerator).prod

/-- The element `g` is the lift of the reflection `t` for the word `l`. -/
structure IsLift (M : CoxeterMatrix B) (l : List B) (t : M.Group) (g : M.BraidGroup) : Prop where
  /-- The element `t` is a reflection. -/
  isReflection : M.toCoxeterSystem.IsReflection t
  /-- The root of `t` is supported on the word. -/
  supported : IsSupported l (positiveRoot M t)
  /-- The element `g` is the lift of the root. -/
  isRootLift : IsRootLift M l (positiveRoot M t) g

/-- The lifts of a list of reflections exist and their product is that of the generators. -/
def HasLifts (M : CoxeterMatrix B) (l : List B) (F : List M.Group) : Prop :=
  ∃ G, List.Forall₂ (IsLift M l) F G ∧ G.prod = braidLift M l

/-- The positive root of a generator is its basis vector. -/
theorem positiveRoot_simple (M : CoxeterMatrix B) (s : B) :
    positiveRoot M (M.simple s) = Pi.single s 1 := by
  rw [← reflectionOf_single]
  exact positiveRoot_reflectionOf (isRoot_single M s) (by simp [Pi.single_nonneg])

omit [Fintype B] [DecidableEq B] in
/-- A generator is its own inverse. -/
theorem simple_inv (M : CoxeterMatrix B) (s : B) : (M.simple s)⁻¹ = M.simple s := by
  simpa using M.toCoxeterSystem.inv_simple s

/-- The lift of a generator. -/
theorem isLift_simple {l : List B} {s : B} (hs : s ∈ l) :
    IsLift M l (M.simple s) (M.braidGenerator s) where
  isReflection := by simpa using M.toCoxeterSystem.isReflection_simple s
  supported b hb := by
    rw [positiveRoot_simple, Pi.single_eq_of_ne]
    rintro rfl
    exact hb hs
  isRootLift := positiveRoot_simple M s ▸ isRootLift_single M l s

/-- A reflection has at most one lift. -/
theorem IsLift.unique {l : List B} {t : M.Group} {g g' : M.BraidGroup} (h : IsLift M l t g)
    (h' : IsLift M l t g') : g = g' :=
  h.isRootLift.unique (positiveRoot_spec h.isReflection).1 h'.isRootLift

/-- A further letter in front keeps the lift. -/
theorem IsLift.cons {l : List B} {t : M.Group} {g : M.BraidGroup} {s : B} (hs : s ∉ l)
    (h : IsLift M l t g) : IsLift M (s :: l) t g where
  isReflection := h.isReflection
  supported b hb := h.supported b (mt (List.mem_cons_of_mem s) hb)
  isRootLift := h.isRootLift.cons hs h.supported

/-- Moving the first letter to the end conjugates the lifts by its generator. -/
theorem isLift_rotate {s : B} {r : List B} (hl : (s :: r).Nodup) {t : M.Group}
    {g : M.BraidGroup} :
    IsLift M (r ++ [s]) ((M.simple s)⁻¹ * t * M.simple s) g ↔
      IsLift M (s :: r) t (M.braidGenerator s * g * (M.braidGenerator s)⁻¹) := by
  by_cases hts : t = M.simple s
  · subst hts
    rw [show (M.simple s)⁻¹ * M.simple s * M.simple s = M.simple s by group]
    constructor <;> intro h
    · rw [h.unique (isLift_simple (by simp)), mul_inv_cancel_right]
      exact isLift_simple List.mem_cons_self
    · have := h.unique (isLift_simple List.mem_cons_self)
      rw [mul_inv_eq_iff_eq_mul] at this
      rw [mul_left_cancel this]
      exact isLift_simple (by simp)
  by_cases ht : M.toCoxeterSystem.IsReflection t
  · obtain ⟨hβ, h0, hβt⟩ := positiveRoot_spec ht
    have hne : positiveRoot M t ≠ Pi.single s 1 := fun e =>
      hts (by rw [← hβt, e, reflectionOf_single])
    have hroot : positiveRoot M ((M.simple s)⁻¹ * t * M.simple s) =
        M.titsRepresentation (M.simple s) (positiveRoot M t) := by
      have := positiveRoot_conj ht (M.simple s) (hβ.nonneg_simple_apply h0 hne)
      rwa [simple_inv] at this ⊢
    have hsupp : IsSupported (r ++ [s]) (M.titsRepresentation (M.simple s) (positiveRoot M t)) ↔
        IsSupported (s :: r) (positiveRoot M t) := by
      rw [isSupported_congr (l' := s :: r) fun b => by simp [or_comm]]
      refine ⟨fun h => ?_, fun h => h.simple_apply M List.mem_cons_self⟩
      simpa only [← End.mul_apply, ← map_mul, ← M.toCoxeterSystem_simple,
        M.toCoxeterSystem.simple_mul_simple_self, map_one, End.one_apply] using
        h.simple_apply M List.mem_cons_self
    constructor
    · rintro ⟨-, h1, h2⟩
      rw [hroot, hsupp] at h1
      rw [hroot] at h2
      exact ⟨ht, h1, (isRootLift_rotate hl hβ h0 h1 hne).1 h2⟩
    · rintro ⟨-, h1, h2⟩
      refine ⟨by simpa using ht.conj (M.simple s)⁻¹, ?_, ?_⟩ <;> rw [hroot]
      · exact hsupp.2 h1
      · exact (isRootLift_rotate hl hβ h0 h1 hne).2 h2
  · refine iff_of_false (fun h => ht ?_) (fun h => ht h.isReflection)
    simpa [mul_assoc] using h.isReflection.conj (M.simple s)

/-- Moving an initial segment to the end conjugates the lifts by its generators. -/
theorem isLift_rotate_word (p q : List B) (hl : (p ++ q).Nodup) {t : M.Group}
    {g : M.BraidGroup} :
    IsLift M (q ++ p)
        ((M.toCoxeterSystem.wordProd p)⁻¹ * t * M.toCoxeterSystem.wordProd p) g ↔
      IsLift M (p ++ q) t (braidLift M p * g * (braidLift M p)⁻¹) := by
  induction p generalizing q t g with
  | nil => simp [braidLift]
  | cons s p ih =>
    rw [List.cons_append] at hl ⊢
    have hl' : (p ++ (q ++ [s])).Nodup := by
      rw [← List.append_assoc]
      exact (List.perm_append_singleton s (p ++ q)).nodup_iff.2 hl
    have h1 := ih (q ++ [s]) hl' (t := (M.simple s)⁻¹ * t * M.simple s) (g := g)
    rw [List.append_assoc, List.singleton_append, ← List.append_assoc] at h1
    have h2 := isLift_rotate hl (t := t) (g := braidLift M p * g * (braidLift M p)⁻¹)
    have e1 : (M.toCoxeterSystem.wordProd (s :: p))⁻¹ * t * M.toCoxeterSystem.wordProd (s :: p) =
        (M.toCoxeterSystem.wordProd p)⁻¹ * ((M.simple s)⁻¹ * t * M.simple s) *
          M.toCoxeterSystem.wordProd p := by
      rw [wordProd_cons, M.toCoxeterSystem_simple]
      group
    have e2 : braidLift M (s :: p) * g * (braidLift M (s :: p))⁻¹ = M.braidGenerator s *
        (braidLift M p * g * (braidLift M p)⁻¹) * (M.braidGenerator s)⁻¹ := by
      rw [braidLift, List.map_cons, List.prod_cons, ← braidLift]
      group
    rw [e1, e2]
    exact h1.trans h2

/-- Conjugation by the Coxeter element and by the product of the generators agree. -/
theorem isLift_conj {l : List B} (hl : l.Nodup) {t : M.Group} {g : M.BraidGroup} :
    IsLift M l ((M.toCoxeterSystem.wordProd l)⁻¹ * t * M.toCoxeterSystem.wordProd l) g ↔
      IsLift M l t (braidLift M l * g * (braidLift M l)⁻¹) := by
  simpa using isLift_rotate_word l [] (by simpa using hl) (t := t) (g := g)

/-- Conjugation by the powers of the Coxeter element and of the product of the generators
agree. -/
theorem isLift_zpow {l : List B} (hl : l.Nodup) (k : ℤ) {t : M.Group} {g : M.BraidGroup} :
    IsLift M l (M.toCoxeterSystem.wordProd l ^ k * t * (M.toCoxeterSystem.wordProd l ^ k)⁻¹) g ↔
      IsLift M l t ((braidLift M l ^ k)⁻¹ * g * braidLift M l ^ k) := by
  set c := M.toCoxeterSystem.wordProd l with hc
  set Δ := braidLift M l
  induction k using Int.induction_on generalizing t g with
  | zero => simp
  | succ n ih =>
    set h := (Δ ^ (n : ℤ))⁻¹ * g * Δ ^ (n : ℤ)
    have h1 : IsLift M l (c ^ (n : ℤ) * (c * t * c⁻¹) * (c ^ (n : ℤ))⁻¹) g ↔
      IsLift M l (c * t * c⁻¹) h := ih
    rw [show c ^ ((n : ℤ) + 1) * t * (c ^ ((n : ℤ) + 1))⁻¹ =
      c ^ (n : ℤ) * (c * t * c⁻¹) * (c ^ (n : ℤ))⁻¹ by group, h1,
      show h = Δ * (Δ⁻¹ * h * Δ) * Δ⁻¹ by group, ← isLift_conj hl, ← hc,
      show c⁻¹ * (c * t * c⁻¹) * c = t by group]
    exact Iff.of_eq (congrArg _ (by simp only [h]; group))
  | pred n ih =>
    have h1 : IsLift M l (c ^ (-(n : ℤ)) * (c⁻¹ * t * c) * (c ^ (-(n : ℤ)))⁻¹) g ↔
      IsLift M l (c⁻¹ * t * c) ((Δ ^ (-(n : ℤ)))⁻¹ * g * Δ ^ (-(n : ℤ))) := ih
    rw [show c ^ (-(n : ℤ) - 1) * t * (c ^ (-(n : ℤ) - 1))⁻¹ =
      c ^ (-(n : ℤ)) * (c⁻¹ * t * c) * (c ^ (-(n : ℤ)))⁻¹ by group, h1, isLift_conj hl]
    exact Iff.of_eq (congrArg _ (by simp only [Δ]; group))

/-- The list turned by a cyclic shift has lifts when the list has them. -/
theorem HasLifts.of_shift {l : List B} (hl : l.Nodup) {u v : List M.Group}
    (h : HasLifts M l (u ++ v.map fun r =>
      (M.toCoxeterSystem.wordProd l)⁻¹ * r * M.toCoxeterSystem.wordProd l)) :
    HasLifts M l (v ++ u) := by
  obtain ⟨G, hG, hprod⟩ := h
  set Δ := braidLift M l
  refine ⟨(G.drop u.length).map (MulAut.conj Δ) ++ G.take u.length, List.rel_append ?_ ?_, ?_⟩
  · rw [List.forall₂_map_right_iff]
    have := List.forall₂_drop u.length hG
    rw [List.drop_left, List.forall₂_map_left_iff] at this
    exact this.imp fun r g hrg => (isLift_conj hl).1 hrg
  · simpa using List.forall₂_take u.length hG
  · rw [List.prod_append, ← map_list_prod, MulAut.conj_apply]
    rw [← List.take_append_drop u.length G, List.prod_append] at hprod
    rw [eq_inv_mul_iff_mul_eq.2 hprod]
    simp only [Δ]
    group

/-- A list has lifts when its conjugate by a power of the Coxeter element has them. -/
theorem HasLifts.of_zpow {l : List B} (hl : l.Nodup) {F : List M.Group} (k : ℤ)
    (h : HasLifts M l (F.map (MulAut.conj (M.toCoxeterSystem.wordProd l ^ k)))) :
    HasLifts M l F := by
  obtain ⟨G, hG, hprod⟩ := h
  rw [List.forall₂_map_left_iff] at hG
  refine ⟨G.map (MulAut.conj (braidLift M l ^ k)⁻¹), List.forall₂_map_right_iff.2
    (hG.imp fun t g htg => ?_), ?_⟩
  · rw [MulAut.conj_apply] at htg ⊢
    rw [inv_inv]
    exact (isLift_zpow hl k).1 htg
  · rw [← map_list_prod, hprod, MulAut.conj_apply]
    group

/-- A list has lifts when its conjugate in a rotated frame has them. -/
theorem HasLifts.of_rotate_word {p q : List B} (hl : (p ++ q).Nodup) {F : List M.Group}
    (h : HasLifts M (q ++ p) (F.map (MulAut.conj (M.toCoxeterSystem.wordProd p)⁻¹))) :
    HasLifts M (p ++ q) F := by
  obtain ⟨G, hG, hprod⟩ := h
  rw [List.forall₂_map_left_iff] at hG
  refine ⟨G.map (MulAut.conj (braidLift M p)), List.forall₂_map_right_iff.2
    (hG.imp fun t g htg => ?_), ?_⟩
  · rw [MulAut.conj_apply]
    exact (isLift_rotate_word p q hl).1 (by simpa using htg)
  · rw [← map_list_prod, hprod, MulAut.conj_apply]
    simp [braidLift, mul_assoc]

/-- A sign change in the orbit of a root has a positive root that the inverse makes negative. -/
theorem exists_zpow_inv_nonpos {c : M.Group} {β : B → ℝ} (hβ : IsRoot M β) (h0 : 0 ≤ β) {k : ℤ}
    (hk : ¬0 ≤ M.titsRepresentation (c ^ k) β) :
    ∃ (j : ℤ) (α : B → ℝ), IsRoot M α ∧ 0 ≤ α ∧ M.titsRepresentation c⁻¹ α ≤ 0 ∧
      reflectionOf M α = c ^ j * reflectionOf M β * (c ^ j)⁻¹ := by
  have hstep : ∀ j : ℤ, M.titsRepresentation c⁻¹ (M.titsRepresentation (c ^ (j + 1)) β) =
      M.titsRepresentation (c ^ j) β := fun j => by
    rw [← End.mul_apply, ← map_mul]
    congr 2
    group
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ¬(0 ≤ M.titsRepresentation (c ^ j) β ↔
      0 ≤ M.titsRepresentation (c ^ (j + 1)) β) := by
    by_contra hall
    push Not at hall
    refine hk ?_
    induction k using Int.induction_on with
    | zero => simpa using h0
    | succ n ih => exact (hall n).1 (by by_contra hc; exact hc (ih hc))
    | pred n ih =>
      have := hall (-(n : ℤ) - 1)
      rw [sub_add_cancel] at this
      exact this.2 (by by_contra hc; exact hc (ih hc))
  rcases (hβ.apply (c ^ (j + 1))).nonneg_or_nonpos with h | h
  · refine ⟨j + 1, _, hβ.apply _, h, ?_, reflectionOf_titsRepresentation hβ _⟩
    rw [hstep]
    exact (hβ.apply _).nonneg_or_nonpos.resolve_left fun h' => hj (iff_of_true h' h)
  · refine ⟨j + 1, -M.titsRepresentation (c ^ (j + 1)) β, (hβ.apply _).neg, neg_nonneg.2 h, ?_,
      by rw [reflectionOf_neg (hβ.apply _), reflectionOf_titsRepresentation hβ]⟩
    rw [map_neg, hstep, neg_nonpos]
    by_contra h'
    exact hj (iff_of_false h' fun hp => (hβ.apply _).not_nonpos hp h)

/-- The factors of a factorisation of a word without repetition are supported on its letters. -/
theorem isSupported_positiveRoot_of_mem {l : List B} (hl : l.Nodup) {F : List M.Group}
    (hF : ∀ t ∈ F, M.toCoxeterSystem.IsReflection t) (hprod : F.prod = M.toCoxeterSystem.wordProd l)
    (hlen : F.length = l.length) {t : M.Group} (ht : t ∈ F) :
    IsSupported l (positiveRoot M t) := fun b hb => by
  obtain ⟨hβ, -, hβt⟩ := positiveRoot_spec (hF t ht)
  refine hβ.apply_eq_zero_of_mem_parabolic (T := {i | i ∈ l}) ?_ hb
  rw [hβt]
  exact mem_closure_of_prod_eq_wordProd M.toCoxeterSystem hl hF hprod hlen ht

/-- One step of the induction: a factor whose orbit changes sign reduces a factorisation to one
of a shorter word. -/
theorem hasLifts_of_orbit {l : List B} (hl : l.Nodup)
    (ih : ∀ r : List B, r.Nodup → (∀ a ∈ r, a ∈ l) → r.length + 1 = l.length →
      ∀ R : List M.Group, (∀ t ∈ R, M.toCoxeterSystem.IsReflection t) →
        R.prod = M.toCoxeterSystem.wordProd r → R.length = r.length → HasLifts M r R)
    {F : List M.Group} (hF : ∀ t ∈ F, M.toCoxeterSystem.IsReflection t)
    (hprod : F.prod = M.toCoxeterSystem.wordProd l) (hlen : F.length = l.length)
    {x : M.Group} (hx : x ∈ F) {k : ℤ}
    (hk : ¬0 ≤ M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ k) (positiveRoot M x)) :
    HasLifts M l F := by
  set c := M.toCoxeterSystem.wordProd l with hc
  obtain ⟨hβ, h0, hβx⟩ := positiveRoot_spec (hF x hx)
  obtain ⟨j, α, hα, hα0, hαn, hαx⟩ := exists_zpow_inv_nonpos hβ h0 hk
  rw [hβx] at hαx
  obtain ⟨⟨i, hi⟩, hαi⟩ := exists_prefix_of_wordProd_inv_nonpos M l hα hα0 hαn
  simp only [Fin.getElem_fin] at hαi
  set a := l.take i with ha
  set s := l[i] with hs
  set b := l.drop (i + 1) with hb
  have hls : l = a ++ s :: b := by
    rw [ha, hs, hb, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hxs : (M.toCoxeterSystem.wordProd a)⁻¹ * (c ^ j * x * (c ^ j)⁻¹) *
      M.toCoxeterSystem.wordProd a = M.simple s := by
    rw [← hαx, hαi, reflectionOf_titsRepresentation (isRoot_single M s), reflectionOf_single]
    group
  obtain ⟨p, q, hFpq⟩ := List.append_of_mem hx
  refine .of_zpow hl j ?_
  have hsplit : F.map (MulAut.conj (c ^ j)) =
      p.map (MulAut.conj (c ^ j)) ++ (c ^ j * x * (c ^ j)⁻¹) :: q.map (MulAut.conj (c ^ j)) := by
    rw [hFpq, List.map_append, List.map_cons, MulAut.conj_apply]
  rw [hsplit]
  set p' := p.map (MulAut.conj (c ^ j))
  set u := (c ^ j * x * (c ^ j)⁻¹) :: q.map (MulAut.conj (c ^ j))
  have hpu : p'.prod * u.prod = c := by
    rw [← List.prod_append, ← hsplit, ← map_list_prod, hprod, MulAut.conj_apply]
    group
  refine .of_shift hl ?_
  set F1 := u ++ p'.map fun r => c⁻¹ * r * c
  have hF1 : F1.prod = c := by
    have e : (p'.map fun r => c⁻¹ * r * c) = p'.map (MulAut.conj c⁻¹) :=
      List.map_congr_left fun r _ => by simp
    rw [List.prod_append, e, ← map_list_prod, MulAut.conj_apply, inv_inv,
      eq_inv_mul_iff_mul_eq.2 hpu]
    group
  have hnd : (b ++ a).Nodup ∧ s ∉ b ++ a := by
    have := hls ▸ hl
    rw [List.nodup_middle, List.nodup_cons] at this
    exact ⟨List.nodup_append_comm.1 this.2, fun h => this.1 (by simpa [or_comm] using h)⟩
  have hF1r : ∀ t ∈ F1, M.toCoxeterSystem.IsReflection t := by
    simp only [F1, u, p', List.mem_append, List.mem_cons, List.mem_map]
    rintro t ((rfl | ⟨r, hr, rfl⟩) | ⟨r', ⟨r, hr, rfl⟩, rfl⟩)
    · exact (hF x hx).conj _
    · exact (hF r (by simp [hFpq, hr])).conj _
    · rw [MulAut.conj_apply]
      simpa only [inv_inv] using ((hF r (by simp [hFpq, hr])).conj (c ^ j)).conj c⁻¹
  set R := (q.map (MulAut.conj (c ^ j)) ++ p'.map fun r => c⁻¹ * r * c).map
    (MulAut.conj (M.toCoxeterSystem.wordProd a)⁻¹)
  have hF2 : F1.map (MulAut.conj (M.toCoxeterSystem.wordProd a)⁻¹) = M.simple s :: R := by
    rw [← hxs]
    simp [F1, u, R, mul_assoc]
  have hRr : ∀ t ∈ R, M.toCoxeterSystem.IsReflection t := fun t ht => by
    have : t ∈ F1.map (MulAut.conj (M.toCoxeterSystem.wordProd a)⁻¹) :=
      hF2 ▸ List.mem_cons_of_mem _ ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 this
    exact (hF1r r hr).conj _
  have hRprod : R.prod = M.toCoxeterSystem.wordProd (b ++ a) := by
    have h := congrArg List.prod hF2
    rw [← map_list_prod, hF1, hc, hls, wordProd_append, wordProd_cons, List.prod_cons,
      M.toCoxeterSystem_simple, MulAut.conj_apply] at h
    rw [wordProd_append, ← mul_left_cancel_iff (a := M.simple s), ← h]
    group
  have hRlen : R.length = (b ++ a).length := by
    have h1 := congrArg List.length hFpq
    have h2 := congrArg List.length hls
    simp [R, p'] at h1 h2 ⊢
    omega
  obtain ⟨G, hG, hGprod⟩ := ih (b ++ a) hnd.1 (fun z hz => by rw [hls]; simp at hz ⊢; tauto)
    (by rw [hls]; simp; omega) R hRr hRprod hRlen
  change HasLifts M l F1
  rw [hls]
  refine .of_rotate_word (hls ▸ hl) ?_
  rw [hF2, List.cons_append]
  exact ⟨M.braidGenerator s :: G, List.forall₂_cons.2 ⟨isLift_simple List.mem_cons_self,
    hG.imp fun t g h => h.cons hnd.2⟩, by simp [hGprod, braidLift]⟩

/-- **A word that misses an index has lifts of all its factorisations.** -/
theorem hasLifts_of_notMem (hM : M.IsIrreducibleAffine) {l : List B} (hl : l.Nodup) {b : B}
    (hb : b ∉ l) {F : List M.Group} (hF : ∀ t ∈ F, M.toCoxeterSystem.IsReflection t)
    (hprod : F.prod = M.toCoxeterSystem.wordProd l) (hlen : F.length = l.length) :
    HasLifts M l F := by
  induction hn : l.length generalizing l F with
  | zero =>
    rw [List.length_eq_zero_iff.1 hn, List.length_eq_zero_iff.1 (hlen.trans hn)]
    exact ⟨[], .nil, rfl⟩
  | succ n ihn =>
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := F) (by omega)
    obtain ⟨k, hk⟩ := exists_zpow_not_nonneg_of_notMem hM hl hb (positiveRoot_spec (hF x hx)).1
      (isSupported_positiveRoot_of_mem hl hF hprod hlen hx)
    exact hasLifts_of_orbit hl (fun r hr hsub hrl R hR hRp hRl =>
      ihn hr (mt (hsub b) hb) hR hRp hRl (by omega)) hF hprod hlen hx hk

/-- **Every factorisation of a Coxeter element of irreducible affine type has lifts.** -/
theorem hasLifts_of_isIrreducibleAffine (hM : M.IsIrreducibleAffine) {l : List B} (hl : l.Nodup)
    (hmem : ∀ b, b ∈ l) {F : List M.Group} (hF : ∀ t ∈ F, M.toCoxeterSystem.IsReflection t)
    (hprod : F.prod = M.toCoxeterSystem.wordProd l) (hlen : F.length = l.length) :
    HasLifts M l F := by
  obtain ⟨α, hα, hd⟩ := exists_defect_ne_zero hM hl hmem (as := F.map (positiveRoot M))
    (by simpa using fun t ht => (positiveRoot_spec (hF t ht)).1)
    (by rw [rootProd_map_positiveRoot hF, hprod])
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hα
  obtain ⟨k, hk⟩ := exists_zpow_not_nonneg_of_defect_ne_zero hM hl hmem
    (positiveRoot_spec (hF x hx)).1 hd
  refine hasLifts_of_orbit hl (fun r hr hsub hrl R hR hRp hRl => ?_) hF hprod hlen hx hk
  obtain ⟨b, hb⟩ : ∃ b, b ∉ r := by
    by_contra hall
    push Not at hall
    have h1 := length_eq_card hr hall
    have h2 := length_eq_card hl hmem
    omega
  exact hasLifts_of_notMem hM hr hb hR hRp hRl

end GarsideBaxter
