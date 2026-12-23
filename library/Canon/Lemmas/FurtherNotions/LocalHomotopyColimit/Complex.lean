/-
The local homotopy colimit of a diagram on the decompositions of an interval.
-/
import Canon.Lemmas.FurtherNotions.LocalHomotopyColimit.Comparison
import Canon.Lemmas.FurtherNotions.LocalHomotopyColimit.Reduced
import Canon.Lemmas.FurtherNotions.LocalHomotopyColimit.VisibleCuts

/-!
# The local homotopy colimit

The local homotopy colimit is the sum of the complexes `F x` over the pairs of a decomposition `x`
and a set `E` of blobs.  The boundary omits the blobs; for an innermost blob one subtracts the
value with the pieces in this blob glued.

## Main definitions

* `FurtherNotions.LocalHocolim.IsBlobDiagram x E`: the pairs.
* `FurtherNotions.LocalHocolim.boundary F`: the boundary.
* `FurtherNotions.LocalHocolim.localHocolim F`: the local homotopy colimit.

## Main results

* `FurtherNotions.LocalHocolim.exists_quasiIso`: it is quasi-isomorphic to the homotopy colimit.
-/

open CategoryTheory ChainFactorization FurtherProofs.BlobGluing FurtherNotions.HomotopyColimit

universe w

noncomputable section

namespace FurtherNotions.LocalHocolim

variable {C : Type} [LinearOrder C] {K : Type w} [CommRing K]
  {F : (Cuts C)ᵒᵈ ⥤ ChainComplex (ModuleCat.{w} K) ℕ} {E : Finset (Blob C)} {B : Blob C}
  {w : Total F} {z : Finset (Blob C) →₀ Total F} {p p' : ℕ → Prop}

/-- The blobs are unions of at least two, but not all, of the pieces between the cuts in `x`, and
two blobs are nested or disjoint.  (Gluing the pieces in a blob with one piece changes nothing, so
such a blob would have no boundary.) -/
def IsBlobDiagram (x : Finset C) (E : Finset (Blob C)) : Prop :=
  (∀ B ∈ E, B.ends.Nonempty ∧ B.ends ⊆ x ∧ ∃ t ∈ x, t ∈ B.interior) ∧
    (E : Set (Blob C)).Pairwise Blob.Compatible

/-- The change of the coefficient if the blob `B` is omitted: for an innermost blob, the value with
the pieces in `B` glued is subtracted. -/
def omission (E : Finset (Blob C)) (B : Blob C) : Total F →ₗ[K] Total F :=
  open scoped Classical in
  if ∃ B' ∈ E.erase B, B'.interior ⊆ B.interior then LinearMap.id
  else LinearMap.id - glue B.interior

variable (F) in
/-- The **boundary**: the differential of the complexes, and the alternating sum of the omissions of
a blob. -/
def boundary : (Finset (Blob C) →₀ Total F) →ₗ[K] (Finset (Blob C) →₀ Total F) :=
  Finsupp.lsum K fun E => Finsupp.lsingle E ∘ₗ inner +
    ∑ B ∈ E, placeSign B E • Finsupp.lsingle (E.erase B) ∘ₗ omission E B ∘ₗ sign

variable (F) in
/-- The chains on pairs of a decomposition and a blob diagram, in the degrees with property `p`. -/
def pairs (p : ℕ → Prop) : Submodule K (Finset (Blob C) →₀ Total F) :=
  chainsOn Set.univ fun E => supportedOn F fun i => p (i.2 + E.card) ∧ IsBlobDiagram i.1.1 E

theorem boundary_single (E : Finset (Blob C)) (w : Total F) :
    boundary F (Finsupp.single E w) = Finsupp.single E (inner w) +
      ∑ B ∈ E, placeSign B E • Finsupp.single (E.erase B) (omission E B (sign w)) := by
  rw [boundary, Finsupp.lsum_single, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

theorem IsBlobDiagram.erase {x : Finset C} (h : IsBlobDiagram x E) (B : Blob C) :
    IsBlobDiagram x (E.erase B) :=
  ⟨fun B' hB' => h.1 B' (Finset.mem_of_mem_erase hB'),
    h.2.mono (Finset.coe_subset.2 (Finset.erase_subset B E))⟩

/-- If the pieces in an innermost blob are glued, the other blobs stay a blob diagram. -/
theorem IsBlobDiagram.outside [DenselyOrdered C] {x : Finset C} (h : IsBlobDiagram x E)
    (hB : B ∈ E) (hB' : ∀ B' ∈ E.erase B, ¬B'.interior ⊆ B.interior) :
    IsBlobDiagram (outside B.interior x) (E.erase B) := by
  refine ⟨fun B' h' => ⟨(h.1 B' (Finset.mem_of_mem_erase h')).1, fun t ht => ?_, ?_⟩,
    (h.erase B).2⟩
  · obtain ⟨-, h1, c, hc, hc'⟩ := h.1 B' (Finset.mem_of_mem_erase h')
    exact mem_outside.2 ⟨h1 ht, fun htB => hB' B' h' (interior_subset_of_mem_ends
      (h.2 (Finset.mem_of_mem_erase h') hB (Finset.ne_of_mem_erase h')) hc' ht htB)⟩
  · obtain ⟨-, h1, c, hc, hc'⟩ := h.1 B' (Finset.mem_of_mem_erase h')
    obtain ⟨t, ht, ht', htB⟩ := exists_mem_notMem_interior (h.1 B hB).2.1 hc hc' (hB' B' h')
    exact ⟨t, mem_outside.2 ⟨ht, htB⟩, ht'⟩

theorem boundary_mem_pairs [DenselyOrdered C] (h : ∀ m, p (m + 1) → p' m) (hz : z ∈ pairs F p) :
    boundary F z ∈ pairs F p' := by
  refine map_mem_of_mem_chainsOn (fun E _ w hw => ?_) hz
  rw [boundary_single]
  refine add_mem (single_mem_chainsOn (Set.mem_univ _) (inner_mem_supportedOn (fun x q hi =>
    ⟨h _ (by rw [← Nat.add_right_comm]; exact hi.1), hi.2⟩) hw)) (sum_mem fun B hB => zsmul_mem
      (single_mem_chainsOn (Set.mem_univ _) ?_) _)
  have hE : (E.erase B).card + 1 = E.card := Finset.card_erase_add_one hB
  have h1 : sign w ∈ supportedOn F fun i =>
      p' (i.2 + (E.erase B).card) ∧ IsBlobDiagram i.1.1 (E.erase B) :=
    supportedOn_mono (fun i hi => ⟨h _ (by rw [add_assoc, hE]; exact hi.1), hi.2.erase B⟩)
      (sign_mem_supportedOn hw)
  rw [omission]
  split
  · exact h1
  · next hB' =>
    push Not at hB'
    exact sub_mem h1 (glue_mem_supportedOn (fun x q hx hi =>
      ⟨h _ (by rw [add_assoc, hE]; exact hi.1), hi.2.outside hB hB'⟩) (sign_mem_supportedOn hw))

variable (F) in
/-- The generators as chains with coefficients that vanish if the cuts in a blob are removed. -/
def expand : (Finset (Blob C) →₀ Total F) →ₗ[K] (Finset (Blob C) →₀ Total F) :=
  Finsupp.lsum K fun E => Finsupp.lsingle E ∘ₗ reduce E

theorem expand_single (E : Finset (Blob C)) (w : Total F) :
    expand F (Finsupp.single E w) = Finsupp.single E (reduce E w) := by
  rw [expand, Finsupp.lsum_single]
  rfl

theorem expand_apply (z : Finset (Blob C) →₀ Total F) (E : Finset (Blob C)) :
    expand F z E = reduce E (z E) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' h h' => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, map_add, h, h']
  | single E' x =>
    rw [expand_single, Finsupp.single_apply, Finsupp.single_apply]
    split
    · next h => rw [h]
    · rw [map_zero]

theorem reduce_omission (hB : B ∈ E) (w : Total F) :
    reduce (E.erase B) (omission E B w) = reduce E w := by
  rw [omission, reduce_erase hB]
  split
  · next h =>
    obtain ⟨B', hB', h⟩ := h
    rw [← glue_of_subset h, glue_reduce hB', map_zero, sub_zero, LinearMap.id_apply]
  · rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, reduce_glue]

theorem diff_expand (z : Finset (Blob C) →₀ Total F) :
    diff F (expand F z) = expand F (boundary F z) := by
  suffices h : diff F ∘ₗ expand F = expand F ∘ₗ boundary F from congr($h z)
  refine Finsupp.lhom_ext fun E w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, boundary_single, expand_single, diff_apply,
    mapSets_id_single, mapSets_id_single, setDiff_single, map_add, expand_single, reduce_inner,
    map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun B hB => ?_)
  rw [map_zsmul, expand_single, reduce_omission hB, reduce_sign]

theorem eq_zero_of_expand (hz : z ∈ pairs F p) (h : expand F z = 0) : z = 0 := by
  ext1 E
  refine DFinsupp.ext fun i => ?_
  by_contra hi
  have hE : z E ≠ 0 := fun h => hi (by rw [h]; rfl)
  have h0 : reduce E (z E) = 0 := (expand_apply z E).symm.trans congr($h E)
  refine hi ((reduce_apply_of_forall (fun B hB => (((hz E hE).2 i hi).2.1 B hB).2.2)
    (z E)).symm.trans ?_)
  rw [h0]
  rfl

variable [DenselyOrdered C]

/-- The blobs of a diagram lie on **the two sides of some cut**. -/
theorem IsBlobDiagram.exists_splitting {x : Finset C} (h : IsBlobDiagram x E) (hx : x.Nonempty) :
    ∃ t ∈ x, ∀ B ∈ E, B.upper ≤ t ∨ t ≤ B.lower := by
  obtain ⟨t, ht, h'⟩ :=
    exists_visible hx (fun B hB => (h.1 B hB).1) (fun B hB => (h.1 B hB).2.1) h.2
  exact ⟨t, ht, fun B hB => or_iff_not_imp_left.2 fun h1 => not_lt.1 fun h2 =>
    h' B hB ⟨h2, not_le.1 h1⟩⟩

theorem boundary_boundary (hz : z ∈ pairs F p) : boundary F (boundary F z) = 0 := by
  have h : boundary F (boundary F z) ∈ pairs F fun _ => True :=
    boundary_mem_pairs (fun _ => id) (boundary_mem_pairs (p' := fun _ => True) (fun _ _ => trivial)
      hz)
  refine eq_zero_of_expand h ?_
  rw [← diff_expand, ← diff_expand, diff_diff]

variable (F) in
/-- The chains on pairs of a decomposition and a blob diagram with their degrees. -/
def pairChains : Subcomplex (boundary F) where
  part n := pairs F (· = n)
  map_part hz := boundary_mem_pairs (fun _ h => Nat.succ_injective h) hz
  map_map := boundary_boundary

variable (F) in
/-- The **local homotopy colimit**: the complex of chains on pairs of a decomposition and a blob
diagram. -/
def localHocolim : ChainComplex (ModuleCat.{w} K) ℕ := (pairChains F).complex

omit [DenselyOrdered C] in
theorem reduce_mem_supportedOn {e : C} (hw : w ∈ supportedOn F fun i => e ∈ i.1.1)
    (hB : glue B.interior w = 0)
    (hE : ∀ B' ∈ E, e ∈ B'.interior → B.interior ⊆ B'.interior) :
    reduce E w ∈ supportedOn F fun i => e ∈ i.1.1 := by
  induction E using Finset.induction_on with
  | empty => rwa [reduce_empty]
  | insert B' E hB' ih =>
    rw [Finset.forall_mem_insert] at hE
    rw [reduce_insert hB']
    refine sub_mem (ih hE.2) ?_
    by_cases he : e ∈ B'.interior
    · rw [← glue_of_subset (hE.1 he), ← reduce_glue B.interior, hB, map_zero, map_zero]
      exact zero_mem _
    · exact glue_mem_supportedOn (fun _ _ _ h => mem_outside.2 ⟨h, he⟩) (ih hE.2)

theorem expand_mem {n : ℕ} (hz : z ∈ pairs F (· = n)) : expand F z ∈ localChains F ∅ n := by
  refine map_mem_of_mem_chainsOn (fun E _ w hw => ?_) hz
  rw [expand_single]
  by_cases h0 : w = 0
  · rw [h0, map_zero, Finsupp.single_zero]
    exact zero_mem _
  obtain ⟨i, hi⟩ := not_forall.1 fun h => h0 (DFinsupp.ext h)
  have hx := (hw i hi).2
  refine single_mem_chainsOn ⟨fun B hB => ⟨(hx.1 B hB).1, by simp⟩, hx.2⟩ (mem_coefficients.2
    ⟨fun j hj => ⟨?_, Finset.empty_subset _, fun B hB e he => ?_⟩, fun B hB => glue_reduce hB w⟩)
  · have h : reduce E w ∈ supportedOn F fun i => i.2 + E.card = n := by
      rw [reduce_apply]
      exact sum_mem fun T _ => Submodule.smul_mem _ _ (glue_mem_supportedOn (fun _ _ _ h => h.1) hw)
    exact h j hj
  · have h : reduce (E.erase B) (w - glue B.interior w) = reduce E w := by
      rw [reduce_erase hB, map_sub, reduce_glue]
    rw [← h] at hj
    refine reduce_mem_supportedOn (B := B) (sub_mem (supportedOn_mono (fun i hi =>
      (hi.2.1 B hB).2.1 he) hw) (glue_mem_supportedOn (fun _ _ _ hi => mem_outside.2
        ⟨(hi.2.1 B hB).2.1 he, Blob.notMem_interior_of_mem_ends he⟩) hw))
      (by rw [map_sub, glue_self, sub_self]) (fun B' hB' he' => ?_) j hj
    obtain ⟨-, -, c, -, hc⟩ := hx.1 B hB
    exact interior_subset_of_mem_ends (hx.2 hB (Finset.mem_of_mem_erase hB')
      (Finset.ne_of_mem_erase hB').symm) hc he he'

omit [DenselyOrdered C] in
theorem exists_expand_eq {n : ℕ} (hz : z ∈ localChains F ∅ n) :
    ∃ y ∈ pairs F (· = n), expand F y = z := by
  classical
  refine map_mem_of_mem_chainsOn (f := LinearMap.id) (S := (pairs F (· = n)).map (expand F))
    (fun E hE w hw => ?_) hz
  obtain ⟨h1, h2⟩ := mem_coefficients.1 hw
  let q (i : Cuts C × ℕ) : Prop := ∀ B ∈ E, ∃ t ∈ i.1.1, t ∈ B.interior
  have hq : w.filter q + w.filter (fun i => ¬q i) = w := DFinsupp.filter_add_filter_not w q
  have h0 : reduce E (w.filter fun i => ¬q i) = 0 := reduce_eq_zero fun i hi => by
    rw [DFinsupp.filter_apply] at hi
    simpa [q] using (ite_ne_right_iff.1 hi).1
  refine ⟨Finsupp.single E (w.filter q), single_mem_chainsOn (Set.mem_univ _) fun i hi => ?_, ?_⟩
  · rw [DFinsupp.filter_apply] at hi
    obtain ⟨hi, hw⟩ := ite_ne_right_iff.1 hi
    exact ⟨(h1 i hw).1, fun B hB => ⟨(hE.1 B hB).1, (h1 i hw).2.2 B hB, hi B hB⟩, hE.2⟩
  · rw [expand_single, LinearMap.id_apply]
    refine congrArg _ ?_
    rw [← add_zero (reduce E _), ← h0, ← map_add, hq, reduce_eq_self h2]

variable (F) in
/-- The generators as chains with coefficients that vanish if the cuts in a blob are removed. -/
def expandMap : localHocolim F ⟶ (localPart F ∅).complex where
  f n := ModuleCat.ofHom ((expand F).restrict (p := pairs F (· = n)) fun _ => expand_mem)
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun v => (localPart F ∅).val_injective j ?_)
    refine ((localPart F ∅).val_d _).trans ((diff_expand _).trans ?_)
    exact congrArg (expand F) ((pairChains F).val_d v).symm

instance isIso_expandMap : IsIso (expandMap F) := by
  have (n : ℕ) : IsIso ((expandMap F).f n) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun v => ?_⟩
    · refine (injective_iff_map_eq_zero ((expandMap F).f n).hom).2 fun v hv => ?_
      exact (pairChains F).val_injective n (eq_zero_of_expand ((pairChains F).val_mem v)
        (congrArg ((localPart F ∅).val n) hv))
    · obtain ⟨y, hy, h⟩ := exists_expand_eq ((localPart F ∅).val_mem v)
      exact ⟨⟨y, hy⟩, (localPart F ∅).val_injective n h⟩
  exact HomologicalComplex.Hom.isIso_of_components _

variable (F) in
/-- The homotopy colimit and the local homotopy colimit are **quasi-isomorphic**. -/
theorem exists_quasiIso : ∃ (Z : ChainComplex (ModuleCat.{w} K) ℕ) (f : Z ⟶ hocolim F)
    (g : Z ⟶ localHocolim F), QuasiIso f ∧ QuasiIso g := by
  have h : QuasiIso (FieldTheoryResults.BlobGluing.hocolimDesc (localCocone F)) := quasiIso_localCocone
  let d : hocolim (Subcomplex.functor (localDiagram F)) ⟶ (localPart F ∅).complex :=
    FieldTheoryResults.BlobGluing.hocolimDesc (localCocone F)
  have hd : QuasiIso d := h
  exact ⟨_, objectMap (projection F), d ≫ inv (expandMap F), quasiIso_projection F, inferInstance⟩

end FurtherNotions.LocalHocolim

end
