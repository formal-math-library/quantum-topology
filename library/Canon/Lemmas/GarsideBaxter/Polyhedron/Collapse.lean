import Canon.Lemmas.GarsideBaxter.Polyhedron.Basic
import Mathlib.Order.WellFounded
import Mathlib.Topology.Order.Lattice

/-!
# Deformations, collapses and matchings

A complex is finitely null when each of its finite subcomplexes deforms, inside a finite
subcomplex, into a finitely null one; a finitely null complex passes nullity on to a subcomplex
onto which its finite subcomplexes retract.  An elementary collapse removes a face `σ` and the
only face above it, `insert v σ`.  It is given by an explicit retraction.  So a well-founded
matching of the faces outside a subcomplex shows that the two complexes are finitely null
together.

* `GarsideBaxter.Polyhedron.isFinitelyNull_of_deformation`: nullity from deformations.
* `GarsideBaxter.Polyhedron.IsFinitelyNull.of_retraction`: nullity of a subcomplex.
* `GarsideBaxter.Polyhedron.exists_collapse`: an elementary collapse.
* `GarsideBaxter.Polyhedron.isFinitelyNull_iff_of_matching`: the well-founded matchings.
-/

open Set Topology

namespace GarsideBaxter.Polyhedron

variable {V : Type*} {K K₀ : PreAbstractSimplicialComplex V}

/-- The union of two finite complexes is finite. -/
theorem finite_sup {A B : PreAbstractSimplicialComplex V} (hA : A.faces.Finite)
    (hB : B.faces.Finite) : (A ⊔ B).faces.Finite :=
  hA.union hB

/-- **Deformation.**  A complex is finitely null when the inclusion of each finite subcomplex is
homotopic, in a finite subcomplex, to a map into a finitely null subcomplex. -/
theorem isFinitelyNull_of_deformation (hne : K.faces.Nonempty)
    (h : ∀ L : PreAbstractSimplicialComplex V, L.faces.Finite → L ≤ K →
      ∃ (K' L₀ L₁ : PreAbstractSimplicialComplex V) (hL : L ≤ L₁) (h₀ : L₀ ≤ L₁)
        (r : C(carrier L, carrier L₀)), IsFinitelyNull K' ∧ K' ≤ K ∧ L₀.faces.Finite ∧
          L₀ ≤ K' ∧ L₁.faces.Finite ∧ L₁ ≤ K ∧ ((inclusion h₀).comp r).Homotopic (inclusion hL)) :
    IsFinitelyNull K := by
  refine ⟨hne, fun Z _ _ _ L hLf hLK f => ?_⟩
  obtain ⟨K', L₀, L₁, hL, h₀, r, hK', hK'K, hL₀f, hL₀K, hL₁f, hL₁K, hr⟩ := h L hLf hLK
  obtain ⟨L₂, h₂, hL₂f, hL₂K, y, hy⟩ := hK'.2 Z L₀ hL₀f hL₀K (r.comp f)
  refine ⟨L₁ ⊔ L₂, hL.trans le_sup_left, finite_sup hL₁f hL₂f,
    sup_le hL₁K (hL₂K.trans hK'K), inclusion (le_sup_right (a := L₁)) y, ?_⟩
  refine (((ContinuousMap.Homotopic.refl (inclusion (le_sup_left (b := L₂)))).comp hr).comp
    (.refl f)).symm.trans ?_
  exact (ContinuousMap.Homotopic.refl (inclusion (le_sup_right (a := L₁)))).comp hy

/-- **Retraction.**  If each finite subcomplex of a finitely null complex maps to a finite
subcomplex of `K₀` by a map that fixes its points in the polyhedron of `K₀`, then `K₀` is
finitely null. -/
theorem IsFinitelyNull.of_retraction (hK : IsFinitelyNull K) (h₀ : K₀ ≤ K)
    (hne : K₀.faces.Nonempty)
    (h : ∀ L : PreAbstractSimplicialComplex V, L.faces.Finite → L ≤ K →
      ∃ (L₀ : PreAbstractSimplicialComplex V) (r : C(carrier L, carrier L₀)),
        L₀.faces.Finite ∧ L₀ ≤ K₀ ∧ ∀ z : carrier L, z.1 ∈ carrier K₀ → (r z : V → ℝ) = z) :
    IsFinitelyNull K₀ := by
  refine ⟨hne, fun Z _ _ _ L hLf hLK f => ?_⟩
  obtain ⟨L', hL', hL'f, hL'K, hnull⟩ := hK.2 Z L hLf (hLK.trans h₀) f
  obtain ⟨L₀, r, hL₀f, hL₀K, hr⟩ := h L' hL'f hL'K
  refine ⟨L ⊔ L₀, le_sup_left, finite_sup hLf hL₀f, sup_le hLK hL₀K, ?_⟩
  have he : (inclusion (le_sup_left (b := L₀))).comp f =
      ((inclusion (le_sup_right (a := L))).comp r).comp ((inclusion hL').comp f) := by
    ext z : 2
    exact (hr (inclusion hL' (f z)) (carrier_mono hLK (f z).2)).symm
  rw [he]
  exact hnull.comp_right _

/-- A point of a polyhedron with a positive coordinate on every vertex of `σ` lies in a simplex
over `σ`. -/
theorem exists_superset_of_pos {σ : Finset V} {z : V → ℝ} (hz : z ∈ carrier K)
    (hpos : ∀ w ∈ σ, 0 < z w) : ∃ ρ ∈ K.faces, z ∈ simplex ρ ∧ σ ⊆ ρ := by
  obtain ⟨ρ, hρ, hzρ, -⟩ := exists_support hz
  exact ⟨ρ, hρ, hzρ, fun w hw => by_contra fun hwρ => (hpos w hw).ne' (hzρ.2.1 w hwρ)⟩

/-- The least coordinate on `σ` of a point of a polyhedron is not negative. -/
theorem inf'_nonneg {σ : Finset V} (hσ : σ.Nonempty) {z : V → ℝ} (hz : z ∈ carrier K) :
    0 ≤ σ.inf' hσ z := by
  obtain ⟨ρ, -, hρ⟩ := mem_carrier.1 hz
  exact Finset.le_inf' hσ z fun w _ => hρ.1 w

/-- **Elementary collapse.**  If `σ` and `insert v σ` are the only faces of `K` over `σ` and
`K₀` has all the other faces, then the polyhedron of `K` retracts to that of `K₀` by a map
homotopic to the identity. -/
theorem exists_collapse [DecidableEq V] {σ : Finset V} {v : V} (hσ : σ.Nonempty) (hv : v ∉ σ)
    (hτ : insert v σ ∈ K.faces)
    (honly : ∀ ρ ∈ K.faces, σ ⊆ ρ → ρ = σ ∨ ρ = insert v σ) (h₀ : K₀ ≤ K)
    (hmem : ∀ ρ ∈ K.faces, ¬σ ⊆ ρ → ρ ∈ K₀.faces) (hσ₀ : σ ∉ K₀.faces) :
    ∃ r : C(carrier K, carrier K₀),
      (∀ z : carrier K, z.1 ∈ carrier K₀ → (r z : V → ℝ) = z) ∧
        ((inclusion h₀).comp r).Homotopic (.id _) := by
  -- the least coordinate on `σ` is moved to `v`
  let m : (V → ℝ) → ℝ := fun z => σ.inf' hσ z
  let r : (V → ℝ) → V → ℝ := fun z w =>
    z w - (if w ∈ σ then m z else 0) + if w = v then (σ.card : ℝ) * m z else 0
  have hm : Continuous m :=
    Continuous.finset_inf'_apply hσ fun w _ => continuous_apply w
  have hrc : Continuous r := continuous_pi fun w => by
    simp only [r]
    split_ifs <;> fun_prop
  have hr0 : ∀ z, m z = 0 → r z = z := fun z h => funext fun w => by simp [r, h]
  have hpos : ∀ z ∈ carrier K, 0 < m z → ∀ w ∈ σ, 0 < z w := fun z _ h w hw =>
    h.trans_le (Finset.inf'_le _ hw)
  have htop : ∀ z ∈ carrier K, 0 < m z → z ∈ simplex (insert v σ) := fun z hz h => by
    obtain ⟨ρ, hρ, hzρ, hσρ⟩ := exists_superset_of_pos hz (hpos z hz h)
    rcases honly ρ hρ hσρ with rfl | rfl
    · exact simplex_mono (Finset.subset_insert _ _) hzρ
    · exact hzρ
  have hmove : ∀ z ∈ carrier K, 0 < m z → ∃ u ∈ σ, r z ∈ simplex ((insert v σ).erase u) := by
    intro z hz h
    obtain ⟨u, hu, hum⟩ := σ.exists_mem_eq_inf' hσ z
    have hzτ := htop z hz h
    have hru : r z u = 0 := by
      simp [r, hu, ne_of_mem_of_not_mem hu hv, m, hum]
    refine ⟨u, hu, fun w => ?_, fun w hw => ?_, ?_⟩
    · by_cases h1 : w ∈ σ
      · simp only [r, if_pos h1, if_neg (ne_of_mem_of_not_mem h1 hv), add_zero, sub_nonneg]
        exact Finset.inf'_le z h1
      · by_cases h2 : w = v
        · subst h2
          simpa [r, h1] using add_nonneg (hzτ.1 w) (by positivity)
        · simp [r, h1, h2, hzτ.1 w]
    · by_cases h1 : w = u
      · rw [h1, hru]
      · have hw' : w ∉ insert v σ := fun h' => hw (Finset.mem_erase.2 ⟨h1, h'⟩)
        simp only [Finset.mem_insert, not_or] at hw'
        simp [r, hw'.1, hw'.2, hzτ.2.1 w (by simp [hw'.1, hw'.2])]
    · rw [Finset.sum_erase _ hru, ← hzτ.2.2, Finset.sum_insert hv, Finset.sum_insert hv]
      have : ∀ w ∈ σ, r z w = z w - m z := fun w hw => by
        simp [r, hw, ne_of_mem_of_not_mem hw hv]
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
      simp [r, hv, nsmul_eq_mul]
  have herase : ∀ u ∈ σ, (insert v σ).erase u ∈ K₀.faces := fun u hu => by
    refine hmem _ ((K.isRelLowerSet_faces hτ).2 (Finset.erase_subset _ _)
      ⟨v, Finset.mem_erase.2 ⟨(ne_of_mem_of_not_mem hu hv).symm, Finset.mem_insert_self _ _⟩⟩)
      fun h => ?_
    exact (Finset.mem_erase.1 (h hu)).1 rfl
  have hfix : ∀ z ∈ carrier K₀, m z = 0 := fun z hz => by
    refine le_antisymm (not_lt.1 fun h => ?_) (inf'_nonneg hσ hz)
    obtain ⟨ρ, hρ, -, hσρ⟩ :=
      exists_superset_of_pos hz (hpos z (carrier_mono h₀ hz) h)
    exact hσ₀ ((K₀.isRelLowerSet_faces hρ).2 hσρ hσ)
  have hmaps : ∀ z ∈ carrier K, r z ∈ carrier K₀ := fun z hz => by
    rcases (inf'_nonneg hσ hz).eq_or_lt with h | h
    · rw [hr0 z h.symm]
      obtain ⟨ρ, hρ, hzρ, hρpos⟩ := exists_support hz
      refine mem_carrier.2 ⟨ρ, hmem ρ hρ fun hσρ => ?_, hzρ⟩
      obtain ⟨u, hu, hum⟩ := σ.exists_mem_eq_inf' hσ z
      exact (hρpos u (hσρ hu)).ne' (hum.symm.trans h.symm)
    · obtain ⟨u, hu, hru⟩ := hmove z hz h
      exact mem_carrier.2 ⟨_, herase u hu, hru⟩
  refine ⟨⟨fun z => ⟨r z, hmaps z z.2⟩, by fun_prop⟩, fun z hz => hr0 _ (hfix _ hz), ?_⟩
  refine homotopic_of_face _ _ fun z => ?_
  rcases (inf'_nonneg hσ z.2).eq_or_lt with h | h
  · obtain ⟨ρ, hρ, hzρ, -⟩ := exists_support z.2
    exact ⟨ρ, hρ, by change r z ∈ _; rwa [hr0 _ h.symm], hzρ⟩
  · obtain ⟨u, hu, hru⟩ := hmove z z.2 h
    exact ⟨_, hτ, simplex_mono (Finset.erase_subset _ _) hru, htop z z.2 h⟩

section Matching

variable [DecidableEq V] {ι : Type*} {σ : ι → Finset V} {v : ι → V}

/-- A complex that consists of faces of `K₀` and of finitely many matched pairs retracts to
its part in `K₀`, up to homotopy. -/
theorem exists_retraction_of_pairs (hσ : ∀ i, (σ i).Nonempty) (hv : ∀ i, v i ∉ σ i)
    (hout : ∀ i, σ i ∉ K₀.faces)
    (hwf : WellFounded fun i j => i ≠ j ∧ σ i ⊆ insert (v j) (σ j)) (S : Finset ι) :
    ∀ L : PreAbstractSimplicialComplex V,
      (∀ i ∈ S, insert (v i) (σ i) ∈ L.faces) →
      (∀ ρ ∈ L.faces, ρ ∈ K₀.faces ∨ ∃ i ∈ S, ρ = σ i ∨ ρ = insert (v i) (σ i)) →
      ∃ r : C(carrier L, carrier (L ⊓ K₀)),
        (∀ z : carrier L, z.1 ∈ carrier (L ⊓ K₀) → (r z : V → ℝ) = z) ∧
          ((inclusion inf_le_left).comp r).Homotopic (.id _) := by
  classical
  induction S using Finset.strongInduction with
  | _ S ih =>
  intro L hS hL
  obtain rfl | hne := S.eq_empty_or_nonempty
  · have hLK : L ≤ L ⊓ K₀ := le_inf le_rfl fun ρ hρ =>
      (hL ρ hρ).resolve_right fun ⟨i, hi, _⟩ => absurd hi (Finset.notMem_empty i)
    exact ⟨inclusion hLK, fun _ _ => rfl, .refl _⟩
  -- an index that is below no other one of `S`
  let R := Relation.TransGen fun i j => i ≠ j ∧ σ i ⊆ insert (v j) (σ j)
  have hR : WellFounded R := hwf.transGen
  obtain ⟨i, hiS, hmax⟩ : ∃ i ∈ S, ∀ j ∈ S, ¬R i j := by
    have : Std.Irrefl fun a b : S => R b.1 a.1 := ⟨fun a => hR.irrefl.irrefl a.1⟩
    have : IsTrans S fun a b => R b.1 a.1 := ⟨fun a b c h h' => h'.trans h⟩
    obtain ⟨i, -, hi⟩ := (Finite.wellFounded_of_trans_of_irrefl
      fun a b : S => R b.1 a.1).has_min univ ⟨⟨_, hne.choose_spec⟩, trivial⟩
    exact ⟨i, i.2, fun j hj => hi ⟨j, hj⟩ trivial⟩
  have honly : ∀ ρ ∈ L.faces, σ i ⊆ ρ → ρ = σ i ∨ ρ = insert (v i) (σ i) := fun ρ hρ hiρ => by
    rcases hL ρ hρ with h | ⟨j, hj, hρj⟩
    · exact absurd ((K₀.isRelLowerSet_faces h).2 hiρ (hσ i)) (hout i)
    · obtain rfl : i = j := by
        by_contra hne
        refine hmax j hj (.single ⟨hne, hiρ.trans ?_⟩)
        rcases hρj with rfl | rfl
        exacts [Finset.subset_insert _ _, subset_rfl]
      exact hρj
  let L' : PreAbstractSimplicialComplex V :=
    { faces := {ρ ∈ L.faces | ¬σ i ⊆ ρ}
      isRelLowerSet_faces := fun _ hρ => ⟨(L.isRelLowerSet_faces hρ.1).1, fun _ hsub hne =>
        ⟨(L.isRelLowerSet_faces hρ.1).2 hsub hne, fun h => hρ.2 (h.trans hsub)⟩⟩ }
  have hL' : L' ≤ L := fun ρ hρ => hρ.1
  obtain ⟨c, hc, hcid⟩ := exists_collapse (hσ i) (hv i) (hS i hiS) honly hL'
    (fun ρ hρ h => ⟨hρ, h⟩) fun h => h.2 subset_rfl
  have hSL' : ∀ j ∈ S.erase i, insert (v j) (σ j) ∈ L'.faces := fun j hj =>
    ⟨hS j (Finset.mem_of_mem_erase hj), fun h =>
      hmax j (Finset.mem_of_mem_erase hj) (.single ⟨(Finset.ne_of_mem_erase hj).symm, h⟩)⟩
  obtain ⟨r, hr, hrid⟩ := ih _ (Finset.erase_ssubset hiS) L' hSL' fun ρ hρ =>
    (hL ρ hρ.1).imp_right fun ⟨j, hj, hρj⟩ => ⟨j, Finset.mem_erase.2 ⟨fun hji => hρ.2 (by
      subst hji; rcases hρj with rfl | rfl
      exacts [subset_rfl, Finset.subset_insert _ _]), hj⟩, hρj⟩
  have hle : L' ⊓ K₀ ≤ L ⊓ K₀ := inf_le_inf_right _ hL'
  have hge : L ⊓ K₀ ≤ L' ⊓ K₀ := fun ρ hρ =>
    ⟨⟨hρ.1, fun h => hout i ((K₀.isRelLowerSet_faces hρ.2).2 h (hσ i))⟩, hρ.2⟩
  refine ⟨(inclusion hle).comp (r.comp c), fun z hz => ?_, ?_⟩
  · have hz' : z.1 ∈ carrier (L' ⊓ K₀) := carrier_mono hge hz
    have hcz : (c z : V → ℝ) = z := hc z (carrier_mono inf_le_left hz')
    exact (hr (c z) (hcz ▸ hz')).trans hcz
  · exact (((ContinuousMap.Homotopic.refl (inclusion hL')).comp hrid).comp (.refl c)).trans hcid

omit [DecidableEq V] in
/-- A well-founded relation with finitely many predecessors of each element has finitely many
elements below each one. -/
theorem finite_reflTransGen {α : Type*} {R : α → α → Prop} (hR : WellFounded R)
    (hfin : ∀ i, {j | R j i}.Finite) (i : α) : {j | Relation.ReflTransGen R j i}.Finite := by
  induction i using hR.induction with
  | _ i ih =>
  refine (((hfin i).biUnion fun k hk => ih k hk).insert i).subset fun j hj => ?_
  rcases Relation.ReflTransGen.cases_tail hj with rfl | ⟨k, hjk, hki⟩
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_biUnion hki hjk)

/-- Every finite subcomplex lies in a finite one from which finitely many pairs can be removed.
-/
theorem exists_finite_closure (hmem : ∀ i, insert (v i) (σ i) ∈ K.faces)
    (hcover : ∀ ρ ∈ K.faces, ρ ∈ K₀.faces ∨ ∃ i, ρ = σ i ∨ ρ = insert (v i) (σ i))
    (hwf : WellFounded fun i j => i ≠ j ∧ σ i ⊆ insert (v j) (σ j))
    {L : PreAbstractSimplicialComplex V} (hLf : L.faces.Finite) (hLK : L ≤ K) :
    ∃ (L' : PreAbstractSimplicialComplex V) (S : Finset ι), L ≤ L' ∧ L'.faces.Finite ∧ L' ≤ K ∧
      (∀ i ∈ S, insert (v i) (σ i) ∈ L'.faces) ∧
        ∀ ρ ∈ L'.faces, ρ ∈ K₀.faces ∨ ∃ i ∈ S, ρ = σ i ∨ ρ = insert (v i) (σ i) := by
  classical
  let R : ι → ι → Prop := fun i j => i ≠ j ∧ σ i ⊆ insert (v j) (σ j)
  -- the lower face determines the pair
  have hinj : Function.Injective σ := fun i j h => by_contra fun hne =>
    hwf.transGen.irrefl.irrefl i (Relation.TransGen.head (show R i j from
      ⟨hne, h ▸ Finset.subset_insert _ _⟩)
      (.single ⟨Ne.symm hne, h.symm ▸ Finset.subset_insert _ _⟩))
  have hfin : ∀ ρ : Finset V, {k | σ k ⊆ ρ}.Finite := fun ρ =>
    (ρ.powerset.finite_toSet.preimage hinj.injOn).subset fun k hk => Finset.mem_powerset.2 hk
  have hS₀ : {j | ∃ i, (∃ ρ ∈ L.faces, σ i ⊆ ρ) ∧ Relation.ReflTransGen R j i}.Finite :=
    ((hLf.biUnion fun ρ _ => hfin ρ).biUnion fun i _ =>
      finite_reflTransGen hwf (fun k => (hfin (insert (v k) (σ k))).subset fun _ h => h.2) i).subset
      fun j ⟨i, ⟨ρ, hρ, hi⟩, hj⟩ => mem_biUnion (mem_biUnion hρ hi) hj
  let S := hS₀.toFinset
  have hpair : ∀ k ρ, ρ = σ k ∨ ρ = insert (v k) (σ k) → σ k ⊆ ρ := by
    rintro k ρ (rfl | rfl)
    exacts [subset_rfl, Finset.subset_insert _ _]
  refine ⟨L ⊔ generated ((fun i => insert (v i) (σ i)) '' (S : Set ι)), S, le_sup_left,
    finite_sup hLf (finite_generated (S.finite_toSet.image _)),
    sup_le hLK (generated_le (by rintro _ ⟨i, -, rfl⟩; exact hmem i)),
    fun i hi => .inr (mem_generated ⟨i, hi, rfl⟩ (Finset.insert_nonempty _ _)), ?_⟩
  rintro ρ (hρ | ⟨hne, _, ⟨i, hi, rfl⟩, hsub⟩)
  · exact (hcover ρ (hLK hρ)).imp_right fun ⟨k, hk⟩ =>
      ⟨k, hS₀.mem_toFinset.2 ⟨k, ⟨ρ, hρ, hpair k ρ hk⟩, .refl⟩, hk⟩
  · refine (hcover ρ ((K.isRelLowerSet_faces (hmem i)).2 hsub hne)).imp_right
      fun ⟨k, hk⟩ => ⟨k, ?_, hk⟩
    obtain ⟨j, hj, hij⟩ := hS₀.mem_toFinset.1 hi
    refine hS₀.mem_toFinset.2 ⟨j, hj, ?_⟩
    rcases eq_or_ne k i with rfl | hki
    · exact hij
    · exact .head ⟨hki, (hpair k ρ hk).trans hsub⟩ hij

/-- **Matchings.**  Let the faces of `K` outside `K₀` be matched in pairs `σ i`,
`insert (v i) (σ i)` so that no infinite descending sequence of different pairs has the lower
face of each below the upper face of the one before.  Then `K` is finitely null exactly when
`K₀` is. -/
theorem isFinitelyNull_iff_of_matching (h₀ : K₀ ≤ K) (hσ : ∀ i, (σ i).Nonempty)
    (hv : ∀ i, v i ∉ σ i) (hmem : ∀ i, insert (v i) (σ i) ∈ K.faces)
    (hout : ∀ i, σ i ∉ K₀.faces)
    (hcover : ∀ ρ ∈ K.faces, ρ ∈ K₀.faces ∨ ∃ i, ρ = σ i ∨ ρ = insert (v i) (σ i))
    (hwf : WellFounded fun i j => i ≠ j ∧ σ i ⊆ insert (v j) (σ j)) :
    IsFinitelyNull K ↔ IsFinitelyNull K₀ := by
  constructor
  · intro hK
    have hret : ∀ L : PreAbstractSimplicialComplex V, L.faces.Finite → L ≤ K →
        ∃ (L₀ : PreAbstractSimplicialComplex V) (r : C(carrier L, carrier L₀)),
          L₀.faces.Finite ∧ L₀ ≤ K₀ ∧ ∀ z : carrier L, z.1 ∈ carrier K₀ → (r z : V → ℝ) = z := by
      intro L hLf hLK
      obtain ⟨L', S, hL, hL'f, -, hS, hcov⟩ := exists_finite_closure hmem hcover hwf hLf hLK
      obtain ⟨r, hr, -⟩ := exists_retraction_of_pairs hσ hv hout hwf S L' hS hcov
      refine ⟨L' ⊓ K₀, r.comp (inclusion hL), hL'f.inter_of_left _, inf_le_right, fun z hz => ?_⟩
      refine hr (inclusion hL z) ?_
      obtain ⟨ρ, hρ, hzρ, hpos⟩ := exists_support z.2
      obtain ⟨η, hη, hzη, hsub⟩ := exists_superset_of_pos hz hpos
      exact mem_carrier.2 ⟨ρ, ⟨hL hρ, (K₀.isRelLowerSet_faces hη).2 hsub
        (L.isRelLowerSet_faces hρ).1⟩, hzρ⟩
    refine hK.of_retraction h₀ ?_ hret
    obtain ⟨ρ, hρ⟩ := hK.1
    obtain ⟨L₀, r, -, hL₀, -⟩ := hret (generated {ρ}) (finite_generated (finite_singleton ρ))
      (generated_le (singleton_subset_iff.2 hρ))
    classical
    obtain ⟨w, hw⟩ := (K.isRelLowerSet_faces hρ).1
    obtain ⟨η, hη, -⟩ := mem_carrier.1 (r ⟨_, mem_carrier.2
      ⟨ρ, mem_generated (mem_singleton ρ) ⟨w, hw⟩, single_mem_simplex hw⟩⟩).2
    exact ⟨η, hL₀ hη⟩
  · intro hK₀
    refine isFinitelyNull_of_deformation (hK₀.1.mono h₀) fun L hLf hLK => ?_
    obtain ⟨L', S, hL, hL'f, hL'K, hS, hcov⟩ := exists_finite_closure hmem hcover hwf hLf hLK
    obtain ⟨r, -, hr⟩ := exists_retraction_of_pairs hσ hv hout hwf S L' hS hcov
    exact ⟨K₀, L' ⊓ K₀, L', hL, inf_le_left, r.comp (inclusion hL), hK₀, h₀,
      hL'f.inter_of_left _, inf_le_right, hL'f, hL'K, hr.comp (.refl (inclusion hL))⟩

end Matching

end GarsideBaxter.Polyhedron
