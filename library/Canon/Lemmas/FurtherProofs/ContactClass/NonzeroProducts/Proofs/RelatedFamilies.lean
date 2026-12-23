/-
Related families of circles and products of Floer classes that are not zero.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.UnitCycles
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.IsReference
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedSides

/-!
# Products that are not zero, and related families

Whether three families of circles have a product that is not zero does not change when the families
are replaced by others that are related to them by isotopies and handleslides.  In one admissible
multi-diagram this follows from associativity and the units of related families.  Two triples of
families on one surface, not in general position to each other, are joined by a third one.

## Main results

* `FurtherProofs.ContactClass.HasNonzeroProduct.change_first`,
  `FurtherProofs.ContactClass.HasNonzeroProduct.change_middle`,
  `FurtherProofs.ContactClass.HasNonzeroProduct.change_last`: one family is replaced.
* `FurtherProofs.ContactClass.HasNonzeroProduct.of_areEquivalentFamilies`: all three are.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open FloerTheory.AbsoluteGrading (isAttachingFamily_of_isDiagramFamily)
open scoped ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.ContactClass

section Changes

variable {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N}

/-- The generators of a product are corners of rigid triangles. -/
theorem support_triangleMap_subset_of_rigid (hil : i ≠ l) (K : D.FamilyOn)
    {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
    (h : ∀ x ∈ A, ∀ y ∈ B, ∀ v : D.Generator i l, (rigidTriangles (range ∘ D.curve i)
      (range ∘ D.curve j) (range ∘ D.curve l) D.w K x.1 y.1 v.1).Nonempty → v ∈ C)
    {s : D.Generator i j →₀ ZMod 2} {t : D.Generator j l →₀ ZMod 2} (hs : (s.support : Set _) ⊆ A)
    (ht : (t.support : Set _) ⊆ B) :
    ((triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
      (s ⊗ₜ t)).support : Set _) ⊆ C := by
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  rw [← Finsupp.mem_supported (ZMod 2), Finsupp.supported_eq_span_single] at hs ht
  rw [← Finsupp.mem_supported (ZMod 2)]
  induction hs using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h h' => rw [TensorProduct.add_tmul, map_add]; exact add_mem h h'
  | smul c _ _ h => rw [← TensorProduct.smul_tmul', map_smul]; exact Submodule.smul_mem _ _ h
  | mem _ hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    induction ht using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h h' => rw [TensorProduct.tmul_add, map_add]; exact add_mem h h'
    | smul c _ _ h => rw [TensorProduct.tmul_smul, map_smul]; exact Submodule.smul_mem _ _ h
    | mem _ hy =>
      obtain ⟨y, hy, rfl⟩ := hy
      refine (Finsupp.mem_supported _ _).2 fun v hv => h x hx y hy v (nonempty_of_ncard_ne_zero
        fun h0 => Finsupp.mem_support_iff.1 hv ?_)
      rw [triangleMap_single_tmul_single_apply, h0, Nat.cast_zero]

/-- The generators of a product. -/
theorem support_triangleMap_subset (hil : i ≠ l) (K : D.FamilyOn) {A : Set (D.Generator i j)}
    {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
    (h : ∀ x ∈ A, ∀ y ∈ B, ∀ v, Nonempty (D.TriClass x y v) → v ∈ C)
    {s : D.Generator i j →₀ ZMod 2} {t : D.Generator j l →₀ ZMod 2} (hs : (s.support : Set _) ⊆ A)
    (ht : (t.support : Set _) ⊆ B) :
    ((triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
      (s ⊗ₜ t)).support : Set _) ⊆ C :=
  support_triangleMap_subset_of_rigid hil K (fun x hx y hy v ⟨_, ψ, _⟩ => h x hx y hy v ⟨ψ⟩) hs ht

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  {P Q R A B C : D.PathOn}

/-- **The rule of Leibniz** for any three families. -/
theorem hatDifferential_product (hD : D.IsAdmissible) (hP : Δ.IsRegularPath 3 i j hij P)
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R) {K : D.FamilyOn}
    (hK : IsFamilyOver Δ i j l P Q R K) (s : D.Generator i j →₀ ZMod 2)
    (t : D.Generator j l →₀ ZMod 2) :
    (D.pair i l hil).hatDifferential R
        (triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K (s ⊗ₜ t)) =
      triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
          ((D.pair i j hij).hatDifferential P s ⊗ₜ t) +
        triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
          (s ⊗ₜ (D.pair j l hjl).hatDifferential Q t) := by
  have he := injective_vec₃ hij hjl hil
  exact hatDifferential_triangleMap (Δ.face _ he (by norm_num)) (by norm_num : (2 : ℝ≥0∞) < 3)
    ENNReal.ofNat_ne_top (isAdmissible_face hD he (by norm_num))
    (isRegularPath_cornerPaths Δ hij hjl hil hP hQ hR) (i := 0) (j := 1) (l := 2) (by decide)
    (by decide) hK s t

/-- **Associativity** for any four families. -/
theorem product_assoc_mem_range (hD : D.IsAdmissible) {hio : i ≠ o} {hjo : j ≠ o} {hlo : l ≠ o}
    (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ.IsRegularPath 3 j l hjl Q)
    (hR : Δ.IsRegularPath 3 i l hil R) (hA : Δ.IsRegularPath 3 i o hio A)
    (hB : Δ.IsRegularPath 3 j o hjo B) (hC : Δ.IsRegularPath 3 l o hlo C)
    {K₁ K₂ K₃ K₄ : D.FamilyOn} (hK₁ : IsFamilyOver Δ i j l P Q R K₁)
    (hK₂ : IsFamilyOver Δ i l o R C A K₂) (hK₃ : IsFamilyOver Δ j l o Q C B K₃)
    (hK₄ : IsFamilyOver Δ i j o P B A K₄) {s : D.Generator i j →₀ ZMod 2}
    {t : D.Generator j l →₀ ZMod 2} {r : D.Generator l o →₀ ZMod 2}
    (hs : (D.pair i j hij).hatDifferential P s = 0)
    (ht : (D.pair j l hjl).hatDifferential Q t = 0)
    (hr : (D.pair l o hlo).hatDifferential C r = 0) :
    triangleMap (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) D.w K₂
          (triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K₁ (s ⊗ₜ t)
            ⊗ₜ r) ∈ LinearMap.range ((D.pair i o hio).hatDifferential A) ↔
        triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) D.w K₄
          (s ⊗ₜ triangleMap (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) D.w K₃
            (t ⊗ₜ r)) ∈ LinearMap.range ((D.pair i o hio).hatDifferential A) := by
  have he := injective_vec₄ hij hjl hil hio hjo hlo
  let J : Fin 4 → Fin 4 → D.PathOn := ![![P, P, R, A], ![P, P, Q, B], ![P, P, P, C], ![P, P, P, P]]
  have hJ : ∀ a b (hab : a < b),
      (Δ.face _ he (by norm_num)).IsRegularPath 3 a b hab.ne (J a b) := by
    intro a b hab
    rw [isRegularPath_face]
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | skip
    exacts [hP, hR, hA, hQ, hB, hC]
  have := triangleMap_assoc_mem_range (Δ.face _ he (by norm_num)) (by norm_num : (2 : ℝ≥0∞) < 3)
    ENNReal.ofNat_ne_top (isAdmissible_face hD he (by norm_num)) hJ (i := 0) (j := 1) (l := 2)
    (o := 3) (by decide) (by decide) (by decide) hK₁ hK₂ hK₃ hK₄ hs ht hr
  exact ⟨fun h => (Submodule.sub_mem_iff_right _ h).1 this,
    fun h => (Submodule.sub_mem_iff_left _ h).1 this⟩

variable {m : Fin D.k} {S : Set (D.Generator i j)} (hk : D.k = 1) (hD : D.IsAdmissible)
include hk hD

/-- **A change of the last family.** -/
theorem HasNonzeroProduct.change_last (h : HasNonzeroProduct D i j l S) (hio : i ≠ o) (hjo : j ≠ o)
    (hlo : l ≠ o) (hlo' : AreEquivalentFamilies (D.w m) (D.curve l) (D.curve o)) :
    HasNonzeroProduct D i j o S := by
  obtain ⟨hij, hjl, hil, Δ, P, Q, R, K₁, hP, hQ, hR, hK₁, x, z, hx, hx0, hz0, hxz⟩ := h
  obtain ⟨A, hA⟩ := exists_regularPath Δ hio
  obtain ⟨B, hB⟩ := exists_regularPath Δ hjo
  obtain ⟨C, hC⟩ := exists_regularPath Δ hlo
  obtain ⟨u, hu⟩ := exists_isUnitCycle hk hD hlo' hC
  obtain ⟨K₂, hK₂⟩ := IsBlock.exists_isFamilyOver Δ hil hlo hio hR hC hA
  obtain ⟨K₃, hK₃⟩ := IsBlock.exists_isFamilyOver Δ hjl hlo hjo hQ hC hB
  obtain ⟨K₄, hK₄⟩ := IsBlock.exists_isFamilyOver Δ hij hjo hio hP hB hA
  refine ⟨hij, hjo, hio, Δ, P, B, A, K₄, hP, hB, hA, hK₄, x, triangleMap (range ∘ D.curve j)
    (range ∘ D.curve l) (range ∘ D.curve o) D.w K₃ (z ⊗ₜ u), hx, hx0, ?_, fun hmem => hxz ?_⟩
  rotate_left
  · exact (hu.right hil hio hR hA hK₂).mem_range _ (by
      rw [hatDifferential_product hD hP hQ hR hK₁, hx0, hz0]
      simp) ((product_assoc_mem_range hD hP hQ hR hA hB hC hK₁ hK₂ hK₃ hK₄ hx0 hz0
        hu.map_eq_zero).2 hmem)
  · rw [hatDifferential_product hD hQ hC hB hK₃, hz0, hu.map_eq_zero]
    simp

/-- **A change of the first family.** -/
theorem HasNonzeroProduct.change_first (h : HasNonzeroProduct D i j l S) (hoi : o ≠ i) (hoj : o ≠ j)
    (hol : o ≠ l) (hoi' : AreEquivalentFamilies (D.w m) (D.curve o) (D.curve i))
    {S' : Set (D.Generator o j)} (hS : ∀ y ∈ torsionGenerators D m o i, ∀ x v,
      Nonempty (D.TriClass y x v) → (x ∈ S ↔ v ∈ S')) : HasNonzeroProduct D o j l S' := by
  obtain ⟨hij, hjl, hil, Δ, P, Q, R, K₃, hP, hQ, hR, hK₃, x, z, hx, hx0, hz0, hxz⟩ := h
  obtain ⟨C, hC⟩ := exists_regularPath Δ hoi
  obtain ⟨A, hA⟩ := exists_regularPath Δ hoj
  obtain ⟨B, hB⟩ := exists_regularPath Δ hol
  obtain ⟨u, hu⟩ := exists_isUnitCycle hk hD hoi' hC
  obtain ⟨K₁, hK₁⟩ := IsBlock.exists_isFamilyOver Δ hoi hij hoj hC hP hA
  obtain ⟨K₂, hK₂⟩ := IsBlock.exists_isFamilyOver Δ hoj hjl hol hA hQ hB
  obtain ⟨K₄, hK₄⟩ := IsBlock.exists_isFamilyOver Δ hoi hil hol hC hR hB
  refine ⟨hoj, hjl, hol, Δ, A, Q, B, K₂, hA, hQ, hB, hK₂, _, z, support_triangleMap_subset hoj K₁
    (fun y hy x hx v hv => (hS y hy x v hv).1 hx) hu.mem_torsion hx, ?_, hz0, fun hmem => hxz ?_⟩
  rotate_left
  · exact (hu.left hil hol hR hB hK₄).mem_range _ (by
      rw [hatDifferential_product hD hP hQ hR hK₃, hx0, hz0]
      simp) ((product_assoc_mem_range hD hC hP hA hB hR hQ hK₁ hK₂ hK₃ hK₄ hu.map_eq_zero hx0
        hz0).1 hmem)
  · rw [hatDifferential_product hD hC hP hA hK₁, hx0, hu.map_eq_zero]
    simp

/-- **A change of the middle family.** -/
theorem HasNonzeroProduct.change_middle (h : HasNonzeroProduct D i j l S) (hio : i ≠ o)
    (hjo : j ≠ o) (hol : o ≠ l) (hjo' : AreEquivalentFamilies (D.w m) (D.curve j) (D.curve o))
    {S' : Set (D.Generator i o)} (hS : ∀ y ∈ torsionGenerators D m j o, ∀ x v,
      Nonempty (D.TriClass x y v) → (x ∈ S ↔ v ∈ S')) : HasNonzeroProduct D i o l S' := by
  obtain ⟨hij, hjl, hil, Δ, P, Q, R, K₄, hP, hQ, hR, hK₄, x, z, hx, hx0, hz0, hxz⟩ := h
  obtain ⟨A, hA⟩ := exists_regularPath Δ hio
  obtain ⟨B, hB⟩ := exists_regularPath Δ hol
  obtain ⟨C, hC⟩ := exists_regularPath Δ hjo
  obtain ⟨u, hu⟩ := exists_isUnitCycle hk hD hjo' hC
  obtain ⟨K₁, hK₁⟩ := IsBlock.exists_isFamilyOver Δ hij hjo hio hP hC hA
  obtain ⟨K₂, hK₂⟩ := IsBlock.exists_isFamilyOver Δ hio hol hil hA hB hR
  obtain ⟨K₃, hK₃⟩ := IsBlock.exists_isFamilyOver Δ hjo hol hjl hC hB hQ
  obtain ⟨z', hz', w, hw⟩ := (hu.left hol hjl hB hQ hK₃).exists_sub_mem_range z hz0
  refine ⟨hio, hol, hil, Δ, A, B, R, K₂, hA, hB, hR, hK₂, _, z', support_triangleMap_subset hio K₁
    (fun x hx y hy v hv => (hS y hy x v hv).1 hx) hx hu.mem_torsion, ?_, hz', fun hmem => hxz ?_⟩
  rotate_left
  · have h₁ := (product_assoc_mem_range hD hP hC hA hR hQ hB hK₁ hK₂ hK₃ hK₄ hx0 hu.map_eq_zero
      hz').1 hmem
    have h₂ := hatDifferential_product hD hP hQ hR hK₄ x w
    rw [hx0, hw, TensorProduct.zero_tmul, map_zero, zero_add, TensorProduct.tmul_sub, map_sub] at h₂
    exact (Submodule.sub_mem_iff_right _ h₁).1 ⟨_, h₂⟩
  · rw [hatDifferential_product hD hP hC hA hK₁, hx0, hu.map_eq_zero]
    simp

end Changes

variable {E : PointedDiagram} {n : ℕ} {m : Fin E.k}

/-- **References join** an admissible multi-diagram of some of their families. -/
theorem exists_areFamilies_cons (hk : E.k = 1) {c : Fin n → CircleFamily E} (h : AreFamilies E c)
    (hA : h.multi.IsAdmissible) {ι : Type*} {F : ι → CircleFamily E} {t : CircleFamily E}
    (ht : IsReference (E.w m) F t) (hF : ∀ i, ∃ j, c i = F j) :
    ∃ h' : AreFamilies E (Fin.cons t c : Fin (n + 1) → _), h'.multi.IsAdmissible := by
  have hf : h.multi.IsFurtherFamily t := ht.isFurtherFamily (M := h.multi) hk hF
  have he : Injective (Fin.cons (Fin.last n) Fin.castSucc : Fin (n + 1) → Fin (n + 1)) :=
    Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi, Fin.castSucc_injective n⟩
  let N := (h.multi.addFamily hf).face _ he (h.two_le.trans n.le_succ)
  have hc : N.curve = (Fin.cons t c : Fin (n + 1) → _) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [N]
    | succ i => simp [N]
  have hN : ∃ h' : AreFamilies E N.curve, h'.multi.IsAdmissible :=
    ⟨⟨N.two_le, fun i => ⟨N.curve_isSmoothEmbedding i, N.curve_disjoint i, fun m => N.w_notMem m i,
      N.component i⟩, N.transverse, fun _ _ _ => circleSet_inter_eq_empty N⟩,
      isAdmissible_face (ht.isAdmissible (M := h.multi) hk hF hA) he (h.two_le.trans n.le_succ)⟩
  rwa [hc] at hN

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {a₀ b₀ : CircleFamily E}
  {S : TupleSystem E} (hk : E.k = 1) (hS : IsPairedSystem χ m a₀ b₀ S)
include hk hS

/-- **Two triples of related families** of one admissible multi-diagram. -/
theorem HasNonzeroProduct.of_areFamilies {c : Fin n → CircleFamily E} (h : AreFamilies E c)
    (hA : h.multi.IsAdmissible) {i j l i' j' l' : Fin n}
    (hi : AreEquivalentFamilies (E.w m) a₀ (c i)) (hj : AreEquivalentFamilies (E.w m) b₀ (c j))
    (hii : AreEquivalentFamilies (E.w m) (c i) (c i'))
    (hjj : AreEquivalentFamilies (E.w m) (c j) (c j'))
    (hll : AreEquivalentFamilies (E.w m) (c l) (c l')) (hd : Injective ![i, j, l, i', j', l'])
    (H : HasNonzeroProduct h.multi i j l (h.gens S i j)) :
    HasNonzeroProduct h.multi i' j' l' (h.gens S i' j') := by
  have hne : ∀ a b : Fin 6, a ≠ b → ![i, j, l, i', j', l'] a ≠ ![i, j, l, i', j', l'] b :=
    fun a b => hd.ne
  have hij : i ≠ j := hne 0 1 (by decide)
  have hij' : i ≠ j' := hne 0 4 (by decide)
  have hjj' : j ≠ j' := hne 1 4 (by decide)
  have hii' : i' ≠ i := hne 3 0 (by decide)
  have hij'' : i' ≠ j' := hne 3 4 (by decide)
  have H₁ := H.change_last hk hA (m := m) (hne 0 5 (by decide)) (hne 1 5 (by decide))
    (hne 2 5 (by decide)) hll
  have H₂ := H₁.change_middle hk hA (m := m) hij' hjj' (hne 4 5 (by decide)) hjj
    (hS.mem_upper h hij hjj' hij' hi hj (hj.trans hjj))
  exact H₂.change_first hk hA (m := m) hii' hij'' (hne 3 5 (by decide))
    (areEquivalentFamilies_curve_symm (D := h.multi) hii)
    (hS.mem_lower h hii' hij' hij'' (hi.trans hii) hi (hj.trans hjj))

/-- **Related triples of families.**  For two admissible triples of families on one surface that are
related by isotopies and handleslides one has a product that is not zero when the other has one. -/
theorem HasNonzeroProduct.of_areEquivalentFamilies {c c' : Fin 3 → CircleFamily E}
    (h : AreFamilies E c) (h' : AreFamilies E c') (hA : h.multi.IsAdmissible)
    (hA' : h'.multi.IsAdmissible) (h0 : AreEquivalentFamilies (E.w m) a₀ (c 0))
    (h1 : AreEquivalentFamilies (E.w m) b₀ (c 1))
    (hc : ∀ i, AreEquivalentFamilies (E.w m) (c i) (c' i))
    (H : HasNonzeroProduct h.multi 0 1 2 (h.gens S 0 1)) :
    HasNonzeroProduct h'.multi 0 1 2 (h'.gens S 0 1) := by
  have hF : ∀ i, IsAttachingFamily (Sum.elim c c' i) (E.w m) := by
    rintro (i | i)
    exacts [isAttachingFamily_of_isDiagramFamily hk (h.isDiagramFamily i) m,
      isAttachingFamily_of_isDiagramFamily hk (h'.isDiagramFamily i) m]
  obtain ⟨t₂, ht₂, e₂⟩ := exists_isReference hk m hF (hF (.inl 2))
  let F₁ : Option (Fin 3 ⊕ Fin 3) → CircleFamily E := fun o => o.elim t₂ (Sum.elim c c')
  have hF₁ : ∀ i, IsAttachingFamily (F₁ i) (E.w m) := by
    rintro (_ | i)
    exacts [ht₂.isAttachingFamily, hF i]
  obtain ⟨t₁, ht₁, e₁⟩ := exists_isReference hk m hF₁ (hF (.inl 1))
  let F₀ : Option (Option (Fin 3 ⊕ Fin 3)) → CircleFamily E := fun o => o.elim t₁ F₁
  have hF₀ : ∀ i, IsAttachingFamily (F₀ i) (E.w m) := by
    rintro (_ | i)
    exacts [ht₁.isAttachingFamily, hF₁ i]
  obtain ⟨t₀, ht₀, e₀⟩ := exists_isReference hk m hF₀ (hF (.inl 0))
  -- the triple with the three references
  let W (d : Fin 3 → CircleFamily E) : Fin 6 → CircleFamily E :=
    Fin.cons t₀ (Fin.cons t₁ (Fin.cons t₂ d : Fin 4 → CircleFamily E) : Fin 5 → CircleFamily E)
  have key : ∀ {d : Fin 3 → CircleFamily E} (hd : AreFamilies E d), hd.multi.IsAdmissible →
      (∀ i, ∃ j, d i = Sum.elim c c' j) → ∃ g : AreFamilies E (W d), g.multi.IsAdmissible := by
    intro d hd hdA hdF
    obtain ⟨g₂, hg₂⟩ := exists_areFamilies_cons hk hd hdA ht₂ hdF
    obtain ⟨g₁, hg₁⟩ := exists_areFamilies_cons hk g₂ hg₂ ht₁ fun i => by
      cases i using Fin.cases with
      | zero => exact ⟨none, rfl⟩
      | succ i => exact (hdF i).imp' some fun _ h => h
    exact exists_areFamilies_cons hk g₁ hg₁ ht₀ fun i => by
      cases i using Fin.cases with
      | zero => exact ⟨none, rfl⟩
      | succ i =>
        cases i using Fin.cases with
        | zero => exact ⟨some none, rfl⟩
        | succ i => exact (hdF i).imp' (some ∘ some) fun _ h => h
  obtain ⟨g, hg⟩ := key h hA fun i => ⟨.inl i, rfl⟩
  obtain ⟨g', hg'⟩ := key h' hA' fun i => ⟨.inr i, rfl⟩
  have he : Injective fun i : Fin 3 => i.succ.succ.succ := fun i j hij => by simpa using hij
  have he' : Injective (![0, 1, 2] : Fin 3 → Fin 6) := by decide
  have h0' := areEquivalentFamilies_curve_symm (D := g.multi) (m := m) (a := 3) (b := 0) e₀
  have h1' := areEquivalentFamilies_curve_symm (D := g.multi) (m := m) (a := 4) (b := 1) e₁
  have h2' := areEquivalentFamilies_curve_symm (D := g.multi) (m := m) (a := 5) (b := 2) e₂
  have H₁ : HasNonzeroProduct g.multi 3 4 5 (g.gens S 3 4) :=
    (hasNonzeroProduct_face_iff (D := g.multi) he (by norm_num) (a := 0) (b := 1) (c := 2) hk hg
      (by decide) (hS.closed g (by decide) h0 h1)).1 H
  have H₂ : HasNonzeroProduct g.multi 0 1 2 (g.gens S 0 1) :=
    H₁.of_areFamilies (i := 3) (j := 4) (l := 5) hk hS g hg h0 h1 e₀ e₁ e₂ (by decide)
  have H₃ := (hasNonzeroProduct_face_iff (D := g.multi) he' (by norm_num) (a := 0) (b := 1) (c := 2)
    hk hg (by decide) (hS.closed g (by decide) (h0.trans e₀) (h1.trans e₁))).2 H₂
  have hW : W c ∘ ![0, 1, 2] = W c' ∘ ![0, 1, 2] := by
    funext i
    fin_cases i <;> rfl
  have H₄ : ∃ r : AreFamilies E (W c ∘ ![0, 1, 2]),
      HasNonzeroProduct r.multi 0 1 2 (r.gens S 0 1) := ⟨g.comp he' (by norm_num), H₃⟩
  rw [hW] at H₄
  obtain ⟨r, H₄⟩ := H₄
  have H₅ : HasNonzeroProduct g'.multi 0 1 2 (g'.gens S 0 1) :=
    (hasNonzeroProduct_face_iff (D := g'.multi) he' (by norm_num) (a := 0) (b := 1) (c := 2)
      hk hg' (by decide) (hS.closed g' (by decide) (h0.trans e₀) (h1.trans e₁))).1 H₄
  have H₆ : HasNonzeroProduct g'.multi 3 4 5 (g'.gens S 3 4) :=
    H₅.of_areFamilies (i := 0) (j := 1) (l := 2) hk hS g' hg' (h0.trans e₀) (h1.trans e₁)
      (h0'.trans (hc 0)) (h1'.trans (hc 1)) (h2'.trans (hc 2)) (by decide)
  exact (hasNonzeroProduct_face_iff (D := g'.multi) he (by norm_num) (a := 0) (b := 1) (c := 2) hk
    hg' (by decide) (hS.closed g' (by decide) (h0.trans (hc 0)) (h1.trans (hc 1)))).2 H₆

end FurtherProofs.ContactClass

end
