/-
Necks which contain several smaller ones.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckWords
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NeckForm

/-!
# Necks which are divided

Copies of surfaces in several necks are replaced by sums of copies in smaller necks.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.neckForm_aeval`: necks which contain several smaller ones.
* `FurtherProofs.PropertyP.SurfaceNeck.insertionForm_eq_neckForm`: slabs which consist of necks.
-/

open Set Function MvPolynomial

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace}

/-- Lists of surfaces in disjoint sets. -/
theorem isSeparated_flatMap {A : Type*} {R : A → Set X.toPiece} (hR : Pairwise (Disjoint on R))
    {L : List A} (hL : L.Nodup) {u : A → List (Place X.toPiece)} (hu : ∀ a, IsSeparated (u a))
    (huR : ∀ a, ∀ p ∈ u a, p.zeros ⊆ R a) {r : List (Place X.toPiece)} (hr : IsSeparated r)
    (hrR : ∀ p ∈ r, ∀ a ∈ L, Disjoint p.zeros (R a)) : IsSeparated (L.flatMap u ++ r) := by
  refine List.pairwise_append.2 ⟨List.pairwise_flatMap.2 ⟨fun a _ => hu a, hL.imp fun hab p hp p'
    hp' => (hR hab).mono (huR _ p hp) (huR _ p' hp')⟩, hr, fun p hp p' hp' => ?_⟩
  obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 hp
  exact ((hrR p' hp' a ha).mono_right (huR a p hp)).symm

namespace SurfaceNeck

variable {K : SurfaceNeck} {T : Type} [Fintype T] {d : T → K.piece → X.toPiece}
  (hd : ∀ t, Piece.IsPart (d t))

theorem coe_allPlaces (m : T → ℕ) : (K.allPlaces hd m : Multiset (Place X.toPiece)) =
    ∑ t, (K.places (hd t) (m t) : Multiset (Place X.toPiece)) := by
  rw [allPlaces, ← Multiset.coe_bind, Finset.coe_toList]
  rfl

variable (hdd : Pairwise (Disjoint on fun t => range (d t))) {n : Counting} (hn : IsInvariant n)
  (hX : X.IsConnected) {l : List (Place X.toPiece)} (hl : IsSeparated l)

include hn hX hdd hl

/-- Insertions in some of the necks. -/
theorem neckForm_rename {S : Type} [Fintype S] {g : S → T} (hg : Injective g)
    (hlg : ∀ p ∈ l, ∀ s, Disjoint p.zeros (range (d (g s)))) (P : MvPolynomial S ℂ) :
    neckForm hd l n (rename g P) = neckForm (fun s => hd (g s)) l n P := by
  have h1 : neckForm hd l n ∘ₗ (rename g).toLinearMap = neckForm (fun s => hd (g s)) l n := by
    refine (basisMonomials S ℂ).ext fun m => ?_
    rw [coe_basisMonomials, neckForm_monomial]
    show neckForm hd l n (rename g (monomial m 1)) = _
    rw [rename_monomial, neckForm_monomial]
    refine congrArg _ (hn.perm hX (isSeparated_allPlaces (fun s => hd (g s))
      (fun i j hij => hdd (hg.ne hij)) hl hlg _)
        (List.Perm.append_right _ (Multiset.coe_eq_coe.1 ?_))).symm
    rw [coe_allPlaces, coe_allPlaces]
    refine Fintype.sum_of_injective g hg _ _ (fun t ht => ?_) fun s => ?_
    · rw [Finsupp.mapDomain_of_notMem_range _ _ ht]
      rfl
    · rw [Finsupp.mapDomain_apply hg]
  exact LinearMap.congr_fun h1 P

/-- Insertions in one of the necks. -/
theorem neckForm_X_pow {t : T} (hlt : ∀ p ∈ l, Disjoint p.zeros (range (d t))) (i : ℕ) :
    neckForm hd l n (MvPolynomial.X t ^ i) = n X (K.places (hd t) i ++ l) := by
  have h1 := neckForm_rename hd hdd hn hX hl (g := fun _ : Unit => t) (fun _ _ _ => rfl)
    (fun p hp _ => hlt p hp) (MvPolynomial.X () ^ i)
  rw [map_pow, rename_X] at h1
  rw [h1, X_pow_eq_monomial, neckForm_monomial]
  simp [allPlaces]

/-- **Necks are replaced by several smaller ones**, one after the other. -/
theorem neckForm_aeval {K' : SurfaceNeck} {A : Type} [Fintype A] {κ : A → K'.piece → X.toPiece}
    (hκ : ∀ a, Piece.IsPart (κ a)) {p : T → A} {R : A → Set X.toPiece}
    (hR : Pairwise (Disjoint on R)) (hdR : ∀ t, range (d t) ⊆ R (p t))
    (hκR : ∀ a, range (κ a) ⊆ R a) (hlR : ∀ q ∈ l, ∀ a, Disjoint q.zeros (R a))
    {Q : A → MvPolynomial T ℂ}
    (hQ : ∀ a, ∀ t ∈ (Q a).vars, p t = a) (h : ∀ a i l, IsSeparated l →
      (∀ q ∈ l, Disjoint q.zeros (R a)) →
        (n X (K'.places (hκ a) i ++ l) : ℂ) = neckForm hd l n (Q a ^ i)) (P : MvPolynomial A ℂ) :
    neckForm hκ l n P = neckForm hd l n (aeval Q P) := by
  suffices h1 : neckForm hκ l n = neckForm hd l n ∘ₗ (aeval Q).toLinearMap from
    LinearMap.congr_fun h1 P
  refine (basisMonomials A ℂ).ext fun i => ?_
  rw [coe_basisMonomials, neckForm_monomial]
  show _ = neckForm hd l n (aeval Q (monomial i 1))
  let u (a : A) := K'.places (hκ a) (i a)
  have hlm (m : T →₀ ℕ) {a : A} (hm : ∀ t, p t = a → m t = 0) (q) (hq : q ∈ K.allPlaces hd m ++ l) :
      Disjoint q.zeros (R a) := by
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨t, ht⟩ := (mem_allPlaces hd).1 hq
      refine (hR fun hta => ?_).mono_left ((zeros_subset_of_mem_places _ ht).trans (hdR t))
      exact List.not_mem_nil (hm t hta ▸ ht)
    · exact hlR q hq a
  have hu (a) (q) (hq : q ∈ u a) : q.zeros ⊆ R a := (zeros_subset_of_mem_places _ hq).trans (hκR a)
  have hsep (m : T →₀ ℕ) {L : List A} (hL : L.Nodup) (hm : ∀ t, p t ∈ L → m t = 0) :
      IsSeparated (L.flatMap u ++ (K.allPlaces hd m ++ l)) :=
    isSeparated_flatMap hR hL (fun a => isSeparated_places (hκ a) _) hu
      (isSeparated_allPlaces hd hdd hl (fun q hq t => (hlR q hq (p t)).mono_right (hdR t)) m)
        fun q hq a ha => hlm m (fun t ht => hm t (ht ▸ ha)) q hq
  have h1 : ∀ {L : List A}, L.Nodup → ∀ m : T →₀ ℕ, (∀ t, p t ∈ L → m t = 0) →
      (n X (L.flatMap u ++ (K.allPlaces hd m ++ l)) : ℂ) =
        neckForm hd l n ((L.map fun a => Q a ^ i a).prod * monomial m 1) := fun {L} hL => by
    induction L with
    | nil =>
      intro m _
      simp [neckForm_monomial]
    | cons a L ih =>
      intro m hm
      obtain ⟨ha, hL'⟩ := List.nodup_cons.1 hL
      have hmL (t) (ht : p t ∈ L) : m t = 0 := hm t (List.mem_cons_of_mem _ ht)
      rw [List.flatMap_cons, List.append_assoc, h a _ _ (hsep m hL' hmL) fun q hq => ?_,
        List.map_cons, List.prod_cons, mul_assoc]
      · conv_lhs => rw [← (Q a ^ i a).support_sum_monomial_coeff]
        conv_rhs => rw [← (Q a ^ i a).support_sum_monomial_coeff]
        rw [Finset.sum_mul, map_sum, map_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hv (t) (ht : v t ≠ 0) : p t = a := hQ a t (vars_pow _ _
          ((mem_vars_iff_mem_support t).2 ⟨v, hv, Finsupp.mem_support_iff.2 ht⟩))
        have hvm (t) (ht : p t ∈ L) : (v + m) t = 0 := by
          rw [Finsupp.add_apply, hmL t ht, add_zero]
          by_contra h1
          exact ha (hv t h1 ▸ ht)
        have h2 : (K.allPlaces hd v ++ (L.flatMap u ++ (K.allPlaces hd m ++ l))).Perm
            (L.flatMap u ++ (K.allPlaces hd (v + m : T →₀ ℕ) ++ l)) := by
          refine (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ ?_)
          rw [← List.append_assoc]
          refine List.Perm.append_right _ (Multiset.coe_eq_coe.1 ?_)
          rw [← Multiset.coe_add, coe_allPlaces, coe_allPlaces, coe_allPlaces,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : v t = 0
          · simp [ht, places, Slab.places]
          · simp [hm t (hv t ht ▸ List.mem_cons_self), places, Slab.places]
        rw [← mul_one (coeff v (Q a ^ i a)), ← smul_eq_mul, ← smul_monomial, map_smul,
          smul_mul_assoc, map_smul, neckForm_monomial, mul_left_comm, monomial_mul, one_mul,
          ← ih hL' _ hvm, hn.perm hX (hsep _ hL' hvm) h2.symm]
      · obtain hq | hq := List.mem_append.1 hq
        · obtain ⟨b, hb, hq⟩ := List.mem_flatMap.1 hq
          exact (hR (i := b) (j := a) fun hba => ha (hba ▸ hb)).mono_left (hu b q hq)
        · exact hlm m (fun t ht => hm t (ht ▸ List.mem_cons_self)) q hq
  have h2 := h1 (Finset.nodup_toList Finset.univ) 0 fun _ _ => rfl
  have h3 : K.allPlaces hd (0 : T →₀ ℕ) = [] := by simp [allPlaces, places, Slab.places]
  rw [h3, List.nil_append] at h2
  refine h2.trans (congrArg _ ?_)
  rw [aeval_monomial, RingHom.map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    Finset.prod_map_toList]
  exact mul_one _

end SurfaceNeck

section Slab

variable {K : SurfaceNeck} {n : Counting} (hn : IsInvariant n) (hX : X.IsConnected) {κ : Type}
  {S : Slab X.toPiece} {d : κ → K.piece → X.toPiece} {E : κ → S.angles}
  (hE : ∀ i, K.IsNeckAngle S (d i) (E i).1) (hd : Pairwise (Disjoint on fun i => range (d i)))
  {l : List (Place X.toPiece)}

include hE in
theorem SurfaceNeck.exists_zeros_subset {w : List κ} {k : ℕ} {p : Place X.toPiece}
    (hp : p ∈ S.places k (w.map E)) : ∃ i ∈ w, p.zeros ⊆ range (d i) := by
  induction w generalizing k with
  | nil => simp [Slab.places] at hp
  | cons j w ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨j, List.mem_cons_self, (hE j).zeros_subset _⟩
    · obtain ⟨i, hi, h⟩ := ih hp
      exact ⟨i, List.mem_cons_of_mem _ hi, h⟩

include hn hX hd in
/-- Surfaces in a slab which consists of necks. -/
theorem SurfaceNeck.number_slabPlaces (m : κ → ℕ) {L : List κ} (hL : L.Nodup) (k : ℕ)
    (hl : IsSeparated l) (hlL : ∀ p ∈ l, ∀ i ∈ L, Disjoint p.zeros (range (d i))) :
    n X (S.places k ((L.flatMap fun i => List.replicate (m i) i).map E) ++ l) =
      n X ((L.flatMap fun i => K.places (hE i).isPart (m i)) ++ l) := by
  induction L generalizing k l with
  | nil => simp [Slab.places]
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.1 hL
    have h1 (p) (hp : p ∈ l) : Disjoint p.zeros (range (d i)) := hlL p hp i List.mem_cons_self
    have h2 (p) (hp : p ∈ l) (j) (hj : j ∈ L) : Disjoint p.zeros (range (d j)) :=
      hlL p hp j (List.mem_cons_of_mem _ hj)
    have h3 (j) (hj : j ∈ L) : j ≠ i := fun h => hi (h ▸ hj)
    set W := (L.flatMap fun i => List.replicate (m i) i).map E
    have h4 (p) (hp : p ∈ S.places (k + m i) W) : ∃ j ∈ L, p.zeros ⊆ range (d j) := by
      obtain ⟨j, hj, h⟩ := exists_zeros_subset hE hp
      obtain ⟨j', hj', h'⟩ := List.mem_flatMap.1 hj
      exact ⟨j, List.eq_of_mem_replicate h' ▸ hj', h⟩
    have h5 : IsSeparated (S.places (k + m i) W ++ l) := List.pairwise_append.2
      ⟨(List.pairwise_append.1 (Slab.isSeparated_places (l := []) .nil (by simp [Slab.IsFree]))).1,
        hl, fun p hp p' hp' => by
          obtain ⟨j, hj, h⟩ := h4 p hp
          exact ((h2 p' hp' j hj).mono_right h).symm⟩
    have h6 (p) (hp : p ∈ S.places (k + m i) W ++ l) : Disjoint p.zeros (range (d i)) := by
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨j, hj, h⟩ := h4 p hp
        exact (hd (h3 j hj)).mono_left h
      · exact h1 p hp
    have h7 : IsSeparated (K.places (hE i).isPart (m i) ++ l) :=
      isSeparated_append (hE i).isPart hl h1 _
    have h8 := ih hL (k + m i) h7 fun p hp j hj => by
      rcases List.mem_append.1 hp with hp | hp
      · exact (hd (h3 j hj)).symm.mono_left (zeros_subset_of_mem_places _ hp)
      · exact h2 p hp j hj
    rw [List.flatMap_cons, List.map_append, List.map_replicate, Slab.places_append,
      List.length_replicate, List.append_assoc, (hE i).places_eq hn hX _ _ h5 h6,
      hn.perm hX (isSeparated_append (hE i).isPart h5 h6 _) (List.perm_append_comm_assoc _ _ _), h8,
      List.flatMap_cons, List.append_assoc]
    refine (hn.perm hX (isSeparated_append (hE i).isPart (isSeparated_flatMap hd hL (fun j =>
      isSeparated_places (hE j).isPart (m j)) (fun j p => zeros_subset_of_mem_places _) hl h2)
        (fun p hp => ?_) _) (List.perm_append_comm_assoc _ _ _)).symm
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨j, hj, hp⟩ := List.mem_flatMap.1 hp
      exact (hd (h3 j hj)).mono_left (zeros_subset_of_mem_places _ hp)
    · exact h1 p hp

include hn hX hd in
/-- **The numbers with surfaces in a slab** which consists of necks. -/
theorem SurfaceNeck.insertionForm_eq_neckForm [Fintype κ] (hl : IsSeparated l)
    (hlS : ∀ p ∈ l, Disjoint p.zeros S.region) :
    insertionForm n S l E = neckForm (fun i => (hE i).isPart) l n := by
  refine (basisMonomials κ ℂ).ext fun m => ?_
  rw [coe_basisMonomials, neckForm_monomial]
  have h1 : (monomial m (1 : ℂ)) = ((Finset.univ.toList.flatMap fun i => List.replicate (m i) i).map
      MvPolynomial.X).prod := by
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ (by simp),
      List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map, ← Finset.prod_map_toList]
    simp [Function.comp_def]
  show insertionForm n S l E (monomial m 1) = _
  rw [h1, insertionForm_prod hn hX hl fun p hp x hx hxS => (disjoint_left.1 (hlS p hp) hx hxS).elim,
    number_slabPlaces hn hX hE hd m (Finset.nodup_toList _) 0 hl fun p hp i _ =>
      (hlS p hp).mono_right (range_subset_iff.2 (hE i).mem_region)]
  rfl

end Slab

end FurtherProofs.PropertyP
