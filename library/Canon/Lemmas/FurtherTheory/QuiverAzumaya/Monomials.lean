/-
Monomials in the generators of the quantised quiver algebra.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Words
import Canon.Lemmas.ShortProofs.QuiverFinite.OverFrobenius

/-!
# Monomials in the generators

The words of length at most `n` in the generators of `D_q(Mat(Q, d))` are combinations of sorted
monomials of degree at most `n`.  Over central scalars that contain the `ℓ`-th powers the sorted
monomials with exponents below `ℓ` span the localised algebra.
-/

noncomputable section

universe u v

namespace FurtherTheory.QuiverAzumaya

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver ShortProofs.QuiverFinite

section Family

variable {k : Type*} [Field k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {C B : Type*} [CommRing C] [Algebra k C] [Ring B] [Algebra k B]
  [Algebra C B] [IsScalarTower k C B] {G : Q.MatrixFamily d B}

/-- The entries of the matrix of an arrow of the doubled quiver. -/
abbrev entries (G : Q.MatrixFamily d B) (x : Q.I₁ ⊕ Q.I₁)
    (u : Fin (d (Q.doubledSource x)) × Fin (d (Q.doubledTarget x))) : B := G x u.1 u.2

variable (C) in
/-- The entries of a reflection matrix exchange up to heavier terms, up to a cast of sizes. -/
theorem exists_weight_of_isReflection {N a b : ℕ} (ha : N = a) (hb : N = b)
    {P : Matrix (Fin a) (Fin b) B}
    (h : IsReflection q (P.submatrix (Fin.cast ha) (Fin.cast hb))) :
    ∃ g : Fin a × Fin b → ℕ, ∀ u v, ∃ c : C, P u.1 u.2 * P v.1 v.2 - c • (P v.1 v.2 * P u.1 u.2) ∈
      higher C (fun w => P w.1 w.2) g 2 (g u + g v) := by
  subst ha hb
  exact ⟨_, exists_exchange_reflection C h⟩

variable (C) in
/-- The entries of each matrix exchange up to shorter or heavier terms. -/
theorem exists_weight (h : IsQuiverFamily q G) (x : Q.I₁ ⊕ Q.I₁) :
    ∃ g : _ → ℕ, ∀ u v, ∃ c : C,
      entries G x u * entries G x v - c • (entries G x v * entries G x u) ∈
        higher C (entries G x) g 2 (g u + g v) := by
  rcases x with e | e
  · by_cases he : Q.s e = Q.t e
    · exact exists_weight_of_isReflection C rfl (congrArg d he) (h.loop e he).aa
    · exact ⟨_, exists_exchange_exch C (h.edge e he).xx⟩
  · by_cases he : Q.s e = Q.t e
    · exact exists_weight_of_isReflection C (congrArg d he) rfl (h.loop e he).dd
    · exact ⟨_, exists_exchange_exch C (h.edge e he).dd⟩

variable (C) in
/-- In the order of the arrows the generators of later matrices move past those of earlier ones. -/
theorem entries_mul_entries_mem (h : IsQuiverFamily q G) {x y : Q.I₁ ⊕ Q.I₁}
    (hxy : Sum.elim id id x < Sum.elim id id y ∨ ∃ e, x = .inl e ∧ y = .inr e) (v u) :
    entries G y v * entries G x u ∈ Submodule.span C (insert 1 (Set.range (entries G x))) *
      Submodule.span C (insert 1 (Set.range (entries G y))) := by
  obtain ⟨c, f⟩ := v
  obtain ⟨a, b⟩ := u
  rcases hxy with hlt | ⟨e, rfl, rfl⟩
  · exact mem_crossSpan_braid C (h.braid x y hlt) c f a b
  by_cases he : Q.s e = Q.t e
  · have h := mem_crossSpan_loop C (h.loop e he) (Fin.cast (congrArg d he.symm) c) f a
      (Fin.cast (congrArg d he.symm) b)
    refine mul_le_mul' (Submodule.span_mono (Set.insert_subset_insert ?_))
      (Submodule.span_mono (Set.insert_subset_insert ?_)) h
    · rintro _ ⟨u, rfl⟩
      exact ⟨(u.1, Fin.cast (congrArg d he) u.2), rfl⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨(Fin.cast (congrArg d he) u.1, u.2), rfl⟩
  · exact mem_crossSpan_edge C (h.edge e he) a b c f

variable (Q) in
/-- The arrows of the doubled quiver in the order in which their matrices pass each other. -/
def arrowList [Fintype Q.I₁] : List (Q.I₁ ⊕ Q.I₁) :=
  (exists_ordered_doubledArrows (Q := Q)).choose

variable [Fintype Q.I₁]

omit [DecidableEq Q.I₀] in
variable (Q) in
/-- The list has every arrow once, in order. -/
theorem arrowList_spec : (arrowList Q).Nodup ∧ (∀ x, x ∈ arrowList Q) ∧
    (arrowList Q).Pairwise fun x y =>
      Sum.elim id id x < Sum.elim id id y ∨ ∃ e, x = .inl e ∧ y = .inr e :=
  (exists_ordered_doubledArrows (Q := Q)).choose_spec

omit [DecidableEq Q.I₀] in
/-- A sum over the entries, read off the list. -/
theorem sum_arrowList (M : Q.Entry d → ℕ) :
    ((arrowList Q).map fun x => ∑ u, M ⟨x, u⟩).sum = ∑ e, M e := by
  obtain ⟨hnd, hall, -⟩ := arrowList_spec Q
  rw [Fintype.sum_sigma, ← List.sum_toFinset _ hnd,
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (hall x)]

/-- The sorted monomial with given exponents. -/
def monomial (G : Q.MatrixFamily d B) (M : Q.Entry d → ℕ) : B :=
  blockMonomial (entries G) (arrowList Q) fun x u => M ⟨x, u⟩

omit [DecidableEq Q.I₀] in
/-- Homomorphisms take monomials to monomials. -/
theorem map_monomial {B' : Type*} [Ring B'] [Algebra k B'] (f : B →ₐ[k] B') (G : Q.MatrixFamily d B)
    (M : Q.Entry d → ℕ) : f (monomial G M) = monomial (fun x => (G x).map f) M := by
  simp only [monomial, blockMonomial, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
  simp only [Function.comp_apply, map_list_prod, List.map_map]
  rfl

omit [DecidableEq Q.I₀] in
/-- The monomial with exponents zero. -/
theorem monomial_zero (G : Q.MatrixFamily d B) : monomial G 0 = 1 := by
  refine List.prod_eq_one fun a ha => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
  rw [List.eq_nil_of_length_eq_zero (l := sortedWord _) (by simp [length_sortedWord])]
  simp

/-- The span of the words of length at most `n` in the entries of the matrices. -/
def wordSpan (k : Type*) [CommRing k] [Algebra k B] (G : Q.MatrixFamily d B) (n : ℕ) :
    Submodule k B :=
  Submodule.span k (insert 1 (⋃ x, Set.range (entries G x))) ^ n

omit [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁] in
/-- One is a word of any length. -/
theorem one_mem_wordSpan (G : Q.MatrixFamily d B) (n : ℕ) : 1 ∈ wordSpan k G n := by
  simpa only [one_pow, wordSpan] using Submodule.pow_mem_pow _
    (Submodule.subset_span (Set.mem_insert (1 : B) (⋃ x, Set.range (entries G x)))) n

omit [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁] in
/-- Shorter words are words of any greater length. -/
theorem wordSpan_mono (G : Q.MatrixFamily d B) {m n : ℕ} (h : m ≤ n) :
    wordSpan k G m ≤ wordSpan k G n := fun a ha => by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wordSpan, pow_add, ← mul_one a]
  exact Submodule.mul_mem_mul ha (one_mem_wordSpan G r)

omit [Fintype Q.I₁] in
/-- The elements of the quantised quiver algebra are words in its generators. -/
theorem exists_mem_wordSpan (a : QuantumQuiverAlgebra q Q d) :
    ∃ n, a ∈ wordSpan k (QuantumQuiverAlgebra.gen q Q d) n := by
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective k _ a
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact ⟨0, Submodule.smul_mem _ r (one_mem_wordSpan _ 0)⟩
  | grade1 e =>
    refine ⟨1, ?_⟩
    rw [wordSpan, pow_one]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨e.1, e.2, rfl⟩))
  | add a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    rw [map_add]
    exact ⟨max m n, add_mem (wordSpan_mono _ (le_max_left m n) hm)
      (wordSpan_mono _ (le_max_right m n) hn)⟩
  | mul a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    rw [map_mul]
    refine ⟨m + n, ?_⟩
    rw [wordSpan, pow_add]
    exact Submodule.mul_mem_mul hm hn

omit [DecidableEq Q.I₀] in
/-- A monomial is a word of its degree. -/
theorem monomial_mem_wordSpan (G : Q.MatrixFamily d B) (M : Q.Entry d → ℕ) :
    monomial G M ∈ wordSpan k G (∑ e, M e) := by
  set V := Submodule.span k (insert 1 (⋃ x, Set.range (entries G x)))
  have hV : ∀ x u, entries G x u ∈ V := fun x u =>
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨x, u, rfl⟩))
  have h1 : ∀ x (w : List _), (w.map (entries G x)).prod ∈ V ^ w.length := fun x w => by
    induction w with
    | nil => exact Submodule.one_le.1 le_rfl
    | cons u w ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      exact Submodule.mul_mem_mul (hV x u) ih
  rw [← sum_arrowList, monomial, blockMonomial, wordSpan]
  induction arrowList Q with
  | nil => exact Submodule.one_le.1 le_rfl
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Submodule.mul_mem_mul (length_sortedWord (fun u => M ⟨x, u⟩) ▸ h1 x _) ih

omit [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁] in
/-- Homomorphisms take words to words. -/
theorem map_wordSpan {B' : Type*} [Ring B'] [Algebra k B'] (f : B →ₐ[k] B')
    (G : Q.MatrixFamily d B) (n : ℕ) :
    (wordSpan k G n).map f.toLinearMap = wordSpan k (fun x => (G x).map f) n := by
  rw [wordSpan, Submodule.map_pow, Submodule.map_span]
  congr 2
  simp [Set.image_insert_eq, Set.image_iUnion, ← Set.range_comp]
  rfl

/-- **Words are combinations of sorted monomials** of at most their length. -/
theorem wordSpan_le (h : IsQuiverFamily q G) (n : ℕ) : wordSpan k G n ≤
    Submodule.span k {a | ∃ M : Q.Entry d → ℕ, ∑ e, M e ≤ n ∧ monomial G M = a} := by
  obtain ⟨hnd, hall, hl⟩ := arrowList_spec Q
  choose g hg using exists_weight k h
  have key := pow_le_blockMonomial hg (arrowList Q) hnd
    (hl.imp fun hxy => entries_mul_entries_mem k h hxy) n
  rw [show (⋃ x ∈ arrowList Q, Set.range (entries G x)) = ⋃ x, Set.range (entries G x) from
    Set.iUnion_congr fun x => by simp [hall x]] at key
  refine key.trans (Submodule.span_mono ?_)
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨fun e => m e.1 e.2, (sum_arrowList fun e : Q.Entry d => m e.1 e.2) ▸ hm, rfl⟩

end Family

section Localized

variable {k : Type*} [Field k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {ℓ : ℕ} {C : Type*} [CommRing C] [Algebra k C]

/-- The entries of a reflection matrix with scalar powers span by their sorted monomials with
exponents below `ℓ`, up to a cast of sizes. -/
theorem adjoin_le_of_reflection {B : Type*} [Ring B] [Algebra k B] [Algebra C B]
    [IsScalarTower k C B] (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) {N a b : ℕ}
    (ha : N = a) (hb : N = b) (P : Matrix (Fin a) (Fin b) B) (f : ReflectionAlgebra q N →ₐ[k] B)
    (hf : (reflGen q N).map f = P.submatrix (Fin.cast ha) (Fin.cast hb))
    (hpow : ∀ i j, ∃ c : C, f (reflectionCoeff q N ℓ i j) = algebraMap C B c) :
    Subalgebra.toSubmodule (Algebra.adjoin C (Set.range fun u : Fin a × Fin b => P u.1 u.2)) ≤
      sortedSpan C (fun u : Fin a × Fin b => P u.1 u.2) ℓ := by
  subst ha hb
  have hA : IsReflection q P := by
    have h := (isReflection_reflGen q).1.map q f
    rwa [hf] at h
  refine adjoin_le_sortedSpan (exists_exchange_reflection C hA) fun u => ?_
  obtain ⟨c, hc⟩ := hpow u.1 u.2
  exact pow_mem_higher_reflection P hq hℓ hℓ1 f hf u.1 u.2 hc

variable [Algebra C (LocalizedQuantumQuiverAlgebra q Q d)]
  [IsScalarTower k C (LocalizedQuantumQuiverAlgebra q Q d)] {G : Q.MatrixFamily d C}
  (hG : ∀ x i j, algebraMap C (LocalizedQuantumQuiverAlgebra q Q d) (G x i j) =
    frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) x i j)
  (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ)

include hG hℓ h1 hq

/-- The entries of one matrix span by their sorted monomials with exponents below `ℓ`. -/
theorem adjoin_entries_le (x : Q.I₁ ⊕ Q.I₁) : Subalgebra.toSubmodule (Algebra.adjoin C
    (Set.range (entries (LocalizedQuantumQuiverAlgebra.gen q Q d) x))) ≤
      sortedSpan C (entries (LocalizedQuantumQuiverAlgebra.gen q Q d) x) ℓ := by
  have hfam := isLocalizedFamily_gen (q := q) (Q := Q) (d := d)
  have hc : ((q : k) - ↑q⁻¹) ^ ℓ ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 fun e =>
    (pow_two_ne_one hℓ h1 hq).1 (by rw [pow_two]; nth_rw 2 [e]; exact q.mul_inv))
  have hs : ∀ (c : C) {y : LocalizedQuantumQuiverAlgebra q Q d} {g : _ → ℕ} {W : ℕ},
      y = algebraMap C _ c → y ∈ higher C (entries (LocalizedQuantumQuiverAlgebra.gen q Q d) x) g
        ℓ W := fun c y g W h => h ▸ algebraMap_mem_higher hℓ.pos c
  rcases x with e | e
  · by_cases he : Q.s e = Q.t e
    · refine adjoin_le_of_reflection hq hℓ h1 (N := d (Q.s e)) rfl (congrArg d he) _
        (loopHomLeft q Q d e he) ?_ fun i j => ⟨_, loopHomLeft_coeff hG e he i j⟩
      ext i j
      simp [loopHomLeft, loopLeft]
    · refine adjoin_le_sortedSpan (exists_exchange_exch C (hfam.edge e he).xx) fun u =>
        hs (algebraMap k C (((q : k) - ↑q⁻¹) ^ ℓ)⁻¹ * G (.inl e) u.1 u.2) ?_
      rw [map_mul, hG, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
      simp only [frobMatrix, dif_neg he, Matrix.of_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · by_cases he : Q.s e = Q.t e
    · refine adjoin_le_of_reflection hq hℓ h1 (N := d (Q.s e)) (congrArg d he) rfl _
        (loopHomRight q Q d e he) ?_ fun i j => ⟨_, loopHomRight_coeff hG e he i j⟩
      ext i j
      simp [loopHomRight, loopRight]
    · refine adjoin_le_sortedSpan (exists_exchange_exch C (hfam.edge e he).dd) fun u =>
        hs (G (.inr e) u.1 u.2) ?_
      rw [hG]
      simp only [frobMatrix, dif_neg he]
      rfl

/-- **The sorted monomials with exponents below `ℓ` span** the localised algebra over `C`. -/
theorem span_monomial [Fintype Q.I₁]
    (hu : ∀ e, IsUnit (sourceFactor (1 : k) G e) ∧ IsUnit (targetFactor (1 : k) G e)) :
    Submodule.span C (Set.range fun m : Q.Entry d → Fin ℓ =>
      monomial (LocalizedQuantumQuiverAlgebra.gen q Q d) fun e => (m e : ℕ)) = ⊤ := by
  obtain ⟨hnd, hall, hl⟩ := arrowList_spec Q
  have : ∀ x : Q.I₁ ⊕ Q.I₁,
      Nonempty (Fin (d (Q.doubledSource x)) × Fin (d (Q.doubledTarget x)) → Fin ℓ) := fun _ =>
    ⟨fun _ => ⟨0, hℓ.pos⟩⟩
  have hspan := exists_span_list C
    (fun x => Set.range (entries (LocalizedQuantumQuiverAlgebra.gen q Q d) x)) _
    (adjoin_entries_le hG hℓ h1 hq) (arrowList Q) hnd (hl.imp fun {x y} hxy => by
      rintro _ ⟨v, rfl⟩ _ ⟨u, rfl⟩
      exact entries_mul_entries_mem C
        (isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).toIsQuiverFamily hxy v u)
  refine eq_top_iff.2 fun a _ => ?_
  have ha : a ∈ Algebra.adjoin C (⋃ x ∈ arrowList Q, Set.range
      (entries (LocalizedQuantumQuiverAlgebra.gen q Q d) x)) := by
    rw [show (⋃ x ∈ arrowList Q, Set.range (entries (LocalizedQuantumQuiverAlgebra.gen q Q d) x)) =
      ⋃ x, genEntries x from Set.iUnion_congr fun x => by simp [hall x, genEntries],
      adjoin_gen_eq_top hG hu hℓ h1 hq]
    exact Algebra.mem_top
  refine Submodule.span_mono ?_ (hspan ha)
  rintro _ ⟨m, rfl⟩
  exact ⟨fun u => m u.1 u.2, rfl⟩

end Localized

end FurtherTheory.QuiverAzumaya

end
