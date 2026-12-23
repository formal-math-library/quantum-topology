/-
The filtered quasi-isomorphism of the grid complexes given by a commutation of two adjacent
columns.
-/
import Canon.Lemmas.Grid.CommutationDegree
import Canon.Lemmas.Grid.CommutationSignedMaps
import Canon.Lemmas.Grid.GradedQuasiIso

/-!
# Commutations of columns and the filtered grid complex

If the grid diagram `G'` arises from `G` by a commutation of two adjacent columns, the two
diagrams, marked compatibly and with the same signs, have quasi-isomorphic filtered grid
complexes (`Grid.Diagram.filteredEquiv_of_swap_of_signs`), by a graded quasi-isomorphism
(`Grid.Diagram.gradedQuasiIso_of_swap`).

The map is the signed count of all the pentagons through one of the two points where the
exchanged circles meet.  It anticommutes with the counts of all empty rectangles and commutes
with the variables.  A pentagon preserves the Maslov grading and lowers the Alexander gradings by
its multiplicities at the `X`s (`Grid.Diagram.labelledDegree_pentChain_snd`), so the part of the
map that preserves the Alexander gradings is the count of the pentagons without `X`, which is a
homotopy equivalence of the associated graded complexes, the homotopies being the counts of
hexagons without `X`.
-/

namespace Grid

namespace Diagram

open MonomialGenerators SubquotientHomology

variable {n l : ℕ} {k : Type*} [CommRing k] {G G' : Diagram n} {i j : Fin n}

section Degree

variable (hij : (i : ℕ) + 1 = j) (hO : G'.O = G.O * Equiv.swap i j)
  (hX : G'.X = G.X * Equiv.swap i j) {ra rb : Fin n} (hOj : InArc ra rb (G.O j))
  (hXj : InArc ra rb (G.X j)) (hOi : InArc rb ra (G.O i)) (hXi : InArc rb ra (G.X i))
  (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
  (hee' : ∀ c, e' (G'.comp (Equiv.swap i j c)) = e (G.comp c))
  (r : EmptyRectB n) (hr : PentCond j ra r.rect) (m : Fin n → ℕ)

include hij hO hOj hOi hr in
/-- A pentagon preserves the Maslov grading, for diagrams with numbered components. -/
theorem labelledDegree_pentChain_fst :
    (G'.labelledDegree e'
        (r.tgt, (m + G.chainExponent (pentChain j i ra r.rect)) ∘ Equiv.swap i j)).1 =
      (G.labelledDegree e (r.src, m)).1 :=
  generatorDegree_pentChain_fst hij G G' hO r hr hOj hOi m

include hij hO hX hOj hXj hOi hXi hee' hr in
/-- **A pentagon lowers the Alexander gradings by its multiplicities at the `X`s**, for diagrams
with numbered components: the Alexander grading number `a` of the generator of the commuted
diagram that a pentagon with 2-chain `C` assigns to the generator `U^m x` of `G` is that of
`U^m x` minus the sum of the multiplicities of `C` at the `X`s of the component number `a`. -/
theorem labelledDegree_pentChain_snd (a : Fin l) :
    (G'.labelledDegree e'
        (r.tgt, (m + G.chainExponent (pentChain j i ra r.rect)) ∘ Equiv.swap i j)).2 a =
      (G.labelledDegree e (r.src, m)).2 a -
        ((∑ c ∈ G.columns (e.symm a), pentChain j i ra r.rect (c, G.X c) : ℤ) : ℚ) := by
  obtain ⟨c, hc⟩ := G'.comp_surjective (e'.symm a)
  have h1 : G.comp (Equiv.swap i j c) = e.symm a := by
    have h := hee' (Equiv.swap i j c)
    rw [Equiv.swap_apply_self, hc, Equiv.apply_symm_apply] at h
    rw [h, Equiv.symm_apply_apply]
  have h2 := generatorDegree_pentChain_snd hij G G' hO r hr hX hOj hXj hOi hXi m c
  rw [hc, h1] at h2
  exact h2

include hij hO hX hOj hXj hOi hXi hee' hr in
/-- A pentagon without `X` preserves the labelled bidegree. -/
theorem labelledDegree_pentChain_of_forall_eq_zero
    (hr0 : ∀ c, pentChain j i ra r.rect (c, G.X c) = 0) :
    G'.labelledDegree e'
        (r.tgt, (m + G.chainExponent (pentChain j i ra r.rect)) ∘ Equiv.swap i j) =
      G.labelledDegree e (r.src, m) := by
  refine Prod.ext (labelledDegree_pentChain_fst hij hO hOj hOi e e' r hr m) (funext fun a => ?_)
  rw [labelledDegree_pentChain_snd hij hO hX hOj hXj hOi hXi e e' hee' r hr m a]
  simp only [hr0, Finset.sum_const_zero, Int.cast_zero, sub_zero]

include hij hO hX hOj hXj hOi hXi hee' hr in
/-- A pentagon that contains an `X` strictly lowers the labelled Alexander multi-grading. -/
theorem labelledDegree_pentChain_lt
    (hr0 : ¬∀ c, pentChain j i ra r.rect (c, G.X c) = 0) :
    (G'.labelledDegree e'
        (r.tgt, (m + G.chainExponent (pentChain j i ra r.rect)) ∘ Equiv.swap i j)).2 <
      (G.labelledDegree e (r.src, m)).2 := by
  have hnn : ∀ a : Fin l,
      (0 : ℚ) ≤ ((∑ c ∈ G.columns (e.symm a), pentChain j i ra r.rect (c, G.X c) : ℤ) : ℚ) :=
    fun a => Int.cast_nonneg (Finset.sum_nonneg fun c _ => pentChain_nonneg j i ra r.rect _)
  obtain ⟨c₀, hc₀⟩ := not_forall.1 hr0
  refine Pi.lt_def.2 ⟨fun a => ?_, e (G.comp c₀), ?_⟩
  · rw [labelledDegree_pentChain_snd hij hO hX hOj hXj hOi hXi e e' hee' r hr m a]
    exact sub_le_self _ (hnn a)
  · rw [labelledDegree_pentChain_snd hij hO hX hOj hXj hOi hXi e e' hee' r hr m]
    refine sub_lt_self _ (Int.cast_pos.2 ?_)
    rw [Equiv.symm_apply_apply]
    exact Finset.sum_pos' (fun c _ => pentChain_nonneg j i ra r.rect _)
      ⟨c₀, G.mem_columns.2 rfl, lt_of_le_of_ne (pentChain_nonneg j i ra r.rect _) (Ne.symm hc₀)⟩

end Degree

/-- **Commutation of two adjacent columns, with the same signs**: the signed count of the
pentagons through the bottom of the row `ra` of a cut of the two arcs is a graded quasi-isomorphism,
with the count of those without `X` as its part preserving the bidegrees. -/
theorem exists_isGradedQuasiIso_of_swap (hij : (i : ℕ) + 1 = j)
    (harc : OnOneArc (G.O i) (G.X i) (G.O j) (G.X j))
    (hO : G'.O = G.O * Equiv.swap i j) (hX : G'.X = G.X * Equiv.swap i j)
    {m : Fin l → Fin n} (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp (Equiv.swap i j c)) = e (G.comp c))
    {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) :
    ∃ ra, G.IsGradedQuasiIso k G' m (Equiv.swap i j ∘ m) e e' S S (G.commPent k S ∅ i j ra)
      (G.commPent k S Finset.univ i j ra) (-1) := by
  obtain ⟨ra, rb, hab, hOj, hXj, hOi, hXi⟩ := harc.exists_cut
  refine ⟨ra, ?_⟩
  have hone : (((1 : ℤˣ) : ℤ) : k) = 1 := by rw [Units.val_one, Int.cast_one]
  have hneg : (((-1 : ℤˣ) : ℤ) : k) = -1 := by
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  have hd : G.blockedBoundary k S ∅ = G.rectOp k S Finset.univ :=
    G.blockedBoundary_empty_eq_rectOp S
  have hd' : G'.blockedBoundary k S ∅ =
      G'.rectOp k S (Finset.univ.map (Equiv.swap i j).toEmbedding) := by
    rw [Finset.map_univ_equiv]
    exact G'.blockedBoundary_empty_eq_rectOp S
  have hφ₀d : G.commPent k S Finset.univ i j ra ∘ₗ G.blockedBoundary k S ∅ =
      (((-1 : ℤˣ) : ℤ) : k) • (G'.blockedBoundary k S ∅ ∘ₗ G.commPent k S Finset.univ i j ra) := by
    refine LinearMap.ext fun v => ?_
    have h := LinearMap.congr_fun
      (rectOp_comp_commPent (B := Finset.univ) hS hij hO hX ra) v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, hneg, neg_smul,
      one_smul, hd, hd']
    exact eq_neg_of_add_eq_zero_right h
  have hunit : ∀ u : ℤˣ, IsUnit (((u : ℤ) : k)) := fun u => by
    simpa using u.isUnit.map (Int.castRingHom k)
  have hq : QuasiIsoOn (G.blockedBoundary k S ∅) (G'.blockedBoundary k S ∅)
      (G.commPent k S Finset.univ i j ra) ⊤ ⊤ := by
    refine QuasiIsoOn.of_homotopyEquiv (H := G.hexOp k S Finset.univ i j ra rb)
      (H' := G'.hexOp k S (Finset.univ.map (Equiv.swap i j).toEmbedding) i j rb ra)
      (ψ := G.commPent' k S Finset.univ i j rb) (hunit (-1)) (hunit 1) (hunit 1)
      (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top)
      (fun _ _ => Submodule.mem_top) (fun c _ => ?_) (fun c _ => ?_) (fun c _ => ?_)
    · have h := LinearMap.congr_fun
        (rectOp_comp_commPent' (B := Finset.univ) hS hij hO hX rb) c
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
      rw [hneg, neg_smul, one_smul, hd, hd']
      exact eq_neg_of_add_eq_zero_right h
    · have h := LinearMap.congr_fun
        (commPent'_comp_commPent (B := Finset.univ) hS hij hab hOj hXj hOi hXi) c
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
      rw [hone, one_smul, h, hd]
      abel
    · have h := LinearMap.congr_fun
        (commPent_comp_commPent' (B := Finset.univ) hS hij hO hX hab hOj hXj hOi hXi) c
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
      rw [hone, one_smul, h, hd']
      abel
  refine ⟨?_, fun a => ?_,
    fun g => ?_, fun g => ?_, hφ₀d, fun c hdc ⟨b', hb'⟩ => ?_, fun c' hdc' => ?_⟩
  · refine LinearMap.ext fun v => ?_
    have h := LinearMap.congr_fun (rectOp_comp_commPent (B := ∅) hS hij hO hX ra) v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      Finset.map_empty] at h
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, hneg, neg_smul,
      one_smul]
    exact eq_neg_of_add_eq_zero_right h
  · have h := commPent_comp_mulVar (G := G) (k := k) (i := i) (j := j) S ∅ ra
      (Equiv.swap i j (m a))
    rwa [Equiv.swap_apply_self] at h
  · obtain ⟨x, v⟩ := g
    rw [commPent_single]
    refine Submodule.sum_mem _ fun r hr => ?_
    have hsrc : r.src = x := (Finset.mem_filter.1 hr).2
    split_ifs with hcond
    · refine Finsupp.single_mem_supported _ _ ?_
      rw [← hsrc]
      exact labelledDegree_pentChain_of_forall_eq_zero hij hO hX hOj hXj hOi hXi e e' hee' r
        hcond.1 v fun c => hcond.2 c (Finset.mem_univ c)
    · exact zero_mem _
  · obtain ⟨x, v⟩ := g
    rw [LinearMap.sub_apply, commPent_single, commPent_single, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun r hr => ?_
    have hsrc : r.src = x := (Finset.mem_filter.1 hr).2
    by_cases h1 : PentCond j ra r.rect
    · by_cases h2 : ∀ c, pentChain j i ra r.rect (c, G.X c) = 0
      · rw [if_pos ⟨h1, fun c hc => absurd hc (Finset.notMem_empty c)⟩,
          if_pos ⟨h1, fun c _ => h2 c⟩, sub_self]
        exact zero_mem _
      · rw [if_pos ⟨h1, fun c hc => absurd hc (Finset.notMem_empty c)⟩,
          if_neg fun h => h2 fun c => h.2 c (Finset.mem_univ c), sub_zero]
        refine Finsupp.single_mem_supported _ _ ⟨?_, ?_⟩
        · rw [← hsrc]
          exact labelledDegree_pentChain_fst hij hO hOj hOi e e' r h1 v
        · rw [← hsrc]
          exact labelledDegree_pentChain_lt hij hO hX hOj hXj hOi hXi e e' hee' r h1 v h2
    · rw [if_neg fun h => h1 h.1, if_neg fun h => h1 h.1, sub_self]
      exact zero_mem _
  · obtain ⟨b, -, hb⟩ := hq.1 c Submodule.mem_top hdc ⟨b', Submodule.mem_top, hb'⟩
    exact ⟨b, hb⟩
  · obtain ⟨c, -, hdc, b', -, hb'⟩ := hq.2 c' Submodule.mem_top hdc'
    exact ⟨c, hdc, b', hb'⟩

/-- **Commutation of two adjacent columns, with the same signs**: the column `c` of `G` is the
column `Equiv.swap i j c` of `G'`. -/
theorem gradedQuasiIso_of_swap (hij : (i : ℕ) + 1 = j)
    (harc : OnOneArc (G.O i) (G.X i) (G.O j) (G.X j))
    (hO : G'.O = G.O * Equiv.swap i j) (hX : G'.X = G.X * Equiv.swap i j)
    {m : Fin l → Fin n} (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp (Equiv.swap i j c)) = e (G.comp c))
    {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) :
    G.GradedQuasiIso k G' m (Equiv.swap i j ∘ m) e e' S S :=
  let ⟨_, h⟩ := exists_isGradedQuasiIso_of_swap hij harc hO hX e e' hee' hS
  ⟨_, _, _, h⟩

/-- **Commutation of two adjacent columns, with the same signs**, gives quasi-isomorphic grid
complexes. -/
theorem filteredEquiv_of_swap_of_signs (hij : (i : ℕ) + 1 = j)
    (harc : OnOneArc (G.O i) (G.X i) (G.O j) (G.X j))
    (hO : G'.O = G.O * Equiv.swap i j) (hX : G'.X = G.X * Equiv.swap i j)
    {m : Fin l → Fin n} (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp (Equiv.swap i j c)) = e (G.comp c))
    (hme : ∀ a, e (G.comp (m a)) = a) {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) :
    G.FilteredEquiv k G' m (Equiv.swap i j ∘ m) e e' S S :=
  (gradedQuasiIso_of_swap hij harc hO hX e e' hee' hS).filteredEquiv hme hS hS

end Diagram

end Grid
