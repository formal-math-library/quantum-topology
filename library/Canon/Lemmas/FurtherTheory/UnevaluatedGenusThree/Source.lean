/-
The relations of the undotted theory before genus three is evaluated.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CircleMorphisms
import Canon.Lemmas.ClarkMorrisonWalker.HalvedHandles
import Canon.Lemmas.FurtherTheory.UnevaluatedGenusThree.Evaluation

/-!
# The undotted relations before genus three is evaluated

Where two is invertible the local relations but that of two dots span what a sphere, a torus less
two, the neck with halved handles and the fringe relations span, a dot being half a handle; adding
genus three gives the local relations.  The fringe relations alone kill a sphere up to the factor
`ω - ω⁻¹`.  Double tori vanish, and circles deloop, before genus three is evaluated.

## Main results

* `FurtherTheory.UnevaluatedGenusThree.sphere_mem_fringe`: the sphere relation is redundant.
* `FurtherTheory.UnevaluatedGenusThree.relationSpan_eq_halved`: the undotted relations.
* `FurtherTheory.UnevaluatedGenusThree.relationSpan_insert_genusThree`: the evaluation at zero.
* `FurtherTheory.UnevaluatedGenusThree.deloop_mem`, `doubleTorus_mem`.
-/

noncomputable section

open scoped Classical

namespace FurtherTheory.UnevaluatedGenusThree

open CategoryTheory Sum ClarkMorrisonWalker ClarkMorrisonWalker.DisorientedSurface
  ClarkMorrisonWalker.LocalPicture ClarkMorrisonWalker.DotReplacement
  ClarkMorrisonWalker.HalvedHandles ClarkMorrisonWalker.DeloopBeside

variable {R : Type} [CommRing R] {ω : Rˣ} {S T : DisorientedSmoothing}

variable (R) in
/-- The relations of the two directions of a small seam circle. -/
abbrev fringeRelations (ω : Rˣ) : Set (LocalCombination R) :=
  {⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (seamDisc true) 1 - Finsupp.single disc (ω : R)⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (seamDisc false) 1 - Finsupp.single disc ((ω⁻¹ : Rˣ) : R)⟩}

/-- A sphere beside a product with a small seam circle on it is, whichever side of the circle is
the small disc, one sphere cut by a seam. -/
theorem exists_seamCut (T : DisorientedSmoothing) :
    ∃ f : DisorientedSurface (T.disjointUnion DisorientedSmoothing.empty)
        (T.disjointUnion (DisorientedSmoothing.ofCircles Unit)),
      (f.comp (disc.insertPicture T)).IsHomeomorphic (sphere.insertPicture T) ∧
      ∀ b, (f.comp ((seamDisc b).insertPicture T)).IsHomeomorphic
        ((Halves.seamedSphere fun _ => 0).insertPicture T) := by
  let X := sphere.insertPicture T
  let ρ : Unit → X.Region := fun _ => inr ()
  let _ : Fintype (DisorientedSurface.product T).Region := Fintype.ofFinite _
  let _ : Fintype X.Region :=
    (inferInstance : Fintype ((DisorientedSurface.product T).Region ⊕ Unit))
  refine ⟨X.puncture ρ, ?_, fun b => ?_⟩
  · let _ : IsEmpty disc.Seam := inferInstanceAs (IsEmpty PEmpty)
    let _ : Fintype disc.Region := (inferInstance : Fintype Unit)
    refine X.puncture_comp_isHomeomorphic ρ disc (Equiv.refl _) (fun _ => rfl) id id
      (fun _ => inr ()) (fun _ => rfl) (fun p => by rcases p with c | c | z <;> rfl) (fun _ => rfl)
      (fun _ => ⟨(), rfl⟩) (fun _ => rfl) (fun r => ?_) fun r => ?_
    · refine Eq.trans ?_ (congrArg (· + _) (sum_ite_id (fun x => X.euler x -
        (Nat.card {k // ρ k = x} : ℤ)) r)).symm
      rw [show (Nat.card {k // ρ k = r} : ℤ) = if inr () = r then 1 else 0 from
        natCard_const_eq _ r]
      show X.euler r = X.euler r - _ + ∑ _p : Unit, if inr () = r then (1 : ℤ) else 0
      rw [Fintype.sum_unique]
      ring
    · refine Eq.trans ?_ (congrArg (· + _) (sum_ite_id X.dots r)).symm
      show X.dots r = X.dots r + ∑ _p : Unit, if inr () = r then 0 else 0
      simp
  · let M := (Halves.seamedSphere fun _ => 0).insertPicture T
    let P := seamDisc b
    let _ : Fintype P.Region := (inferInstance : Fintype Bool)
    refine X.puncture_comp_picture ρ P (M := M) (Sum.map id PEmpty.elim) inr
      (Sum.elim (fun m => inl (inl m)) inr) (Sum.map id fun _ => !b)
      (fun r : Bool => inr (if r then b else !b))
      (Sum.elim (fun r => inl (inl r)) fun x : Bool => inr (x == b)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro (m | z) <;> rfl
    · rintro ((m | z) | z)
      exacts [rfl, z.elim, rfl]
    · rintro (((m | m) | (m | m)) | (m | m)) <;> rfl
    · rintro (r | (x : Bool))
      · rfl
      · exact congrArg inr (by cases x <;> cases b <;> rfl)
    · rintro ((c | c) | c | ⟨m | z, i⟩)
      exacts [rfl, c.elim, rfl, rfl, z.elim]
    · exact fun _ => rfl
    · exact fun z i => congrArg inr (by cases i <;> cases b <;> rfl)
    · rintro ((r | u) | (r : Bool))
      · rfl
      · refine (Quot.sound (.inl ⟨inr (), rfl, rfl⟩)).trans ?_
        exact congrArg (fun r : Bool => Quot.mk _ (Sum.inr (Sum.inr r)))
          (show false = ((!b) == b) by cases b <;> rfl)
      · exact congrArg (fun r : Bool => Quot.mk _ (Sum.inr (Sum.inr r)))
          (show r = ((if r then b else !b) == b) by cases r <;> cases b <;> rfl)
    · intro r
      refine Eq.trans ?_ (congrArg₂ (· + ·) (Fintype.sum_sum_type (α₁ :=
        (DisorientedSurface.product T).Region) (α₂ := Unit) _) (Fintype.sum_bool _)).symm
      rcases r with r | (x : Bool)
      · simp [M, X, ρ, sphere, Halves.seamedSphere, insertPicture]
      · cases b <;> cases x <;>
          simp [M, X, ρ, P, seamDisc, sphere, Halves.seamedSphere, insertPicture]
    · intro r
      refine Eq.trans ?_ (congrArg₂ (· + ·) (Fintype.sum_sum_type (α₁ :=
        (DisorientedSurface.product T).Region) (α₂ := Unit) _) (Fintype.sum_bool _)).symm
      rcases r with r | (x : Bool)
      · simp [M, X, sphere, Halves.seamedSphere, insertPicture]
      · cases b <;> cases x <;>
          simp [M, X, P, seamDisc, sphere, Halves.seamedSphere, insertPicture]

/-- **The sphere relation follows from the fringe relations**, up to the factor `ω - ω⁻¹`: a small
seam circle on a sphere costs `ω` seen from one side and `ω⁻¹` seen from the other. -/
theorem sphere_mem_fringe (ω : Rˣ) (T : DisorientedSmoothing) :
    ((ω : R) - ((ω⁻¹ : Rˣ) : R)) • (single (sphere.insertPicture T) :
        Free.of R (T.disjointUnion DisorientedSmoothing.empty) ⟶ Free.of R T) ∈
      relationSpan (fringeRelations R ω) _ _ := by
  obtain ⟨f, hd, hs⟩ := exists_seamCut T
  have h₁ := comp_glue_mem (T := T) (L := fringeRelations R ω) (Set.mem_insert _ _) (single f)
  have h₂ := comp_glue_mem (T := T) (L := fringeRelations R ω)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (single f)
  rw [glueRelation_sub, Preadditive.comp_sub, Linear.comp_smul, single_comp (hs true),
    single_comp hd] at h₁
  rw [glueRelation_sub, Preadditive.comp_sub, Linear.comp_smul, single_comp (hs false),
    single_comp hd] at h₂
  convert sub_mem h₂ h₁ using 1
  rw [sub_smul]
  abel

/-- Where two dots are one handle: a handle is twice a dot as soon as necks can be cut. -/
theorem addHandle_sub_mem {L : Set (LocalCombination R)} (ht : neck ∈ L)
    (X : DisorientedSurface S T) (a : X.Region) :
    (single (addHandle X a) : Free.of R S ⟶ Free.of R T) - single (X.addDot a) -
      single (X.addDot a) ∈ relationSpan L _ _ := by
  let _ : Fintype X.Region := Fintype.ofFinite _
  obtain ⟨f, hM, hA, hB⟩ := exists_neckCut (X := X) (M := addHandle X a) a a (Equiv.refl _)
    (fun _ => rfl) id id (fun _ => rfl) (fun p => by rcases p with c | c | z <;> rfl) rfl
    (fun _ => .inl rfl)
    (fun r => by
      refine Eq.trans ?_ (congrArg (· - _) (sum_ite_id X.euler r)).symm
      show X.euler r - (if r = a then (2 : ℤ) else 0) = X.euler r - if a = r then 2 else 0
      exact congrArg (X.euler r - ·)
        (ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl))
    fun r => (sum_ite_id X.dots r).symm
  have h := comp_glue_mem (T := T) ht (single f)
  rwa [show glueRelation T (neck : LocalCombination R) =
      single (tube.insertPicture T) - single (dottedFirst.insertPicture T) -
        single (dottedSecond.insertPicture T) from by
      simp only [glueRelation, neck, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
      rfl, Preadditive.comp_sub, Preadditive.comp_sub, single_comp hM, single_comp hA,
    single_comp hB] at h

/-- The sphere is one of the relations before genus three is evaluated. -/
theorem mem_relations_sphere :
    (⟨DisorientedSmoothing.empty, Finsupp.single sphere 1⟩ : LocalCombination R) ∈
      relations R ω := by
  refine ⟨Set.mem_insert _ _, fun h => ?_⟩
  have := congrArg (fun r : LocalCombination R => Nat.card r.1.Circle) (Set.mem_singleton_iff.1 h)
  simp [DisorientedSmoothing.empty, DisorientedSmoothing.ofCircles] at this

/-- So is the sphere with a dot. -/
theorem mem_relations_dottedSphere :
    (dottedSphere : LocalCombination R) ∈ relations R ω := by
  refine ⟨by simp [localRelations], fun h => ?_⟩
  have := congrArg (fun r : LocalCombination R => Nat.card r.1.Circle) (Set.mem_singleton_iff.1 h)
  simp [DisorientedSmoothing.empty,
    DisorientedSmoothing.ofCircles] at this

/-- So is cutting a neck. -/
theorem mem_relations_neck : (neck : LocalCombination R) ∈ relations R ω := by
  refine ⟨by simp [localRelations], fun h => ?_⟩
  have := congrArg (fun r : LocalCombination R => Nat.card r.1.Circle) (Set.mem_singleton_iff.1 h)
  simp [DisorientedSmoothing.ofCircles] at this

/-- A sphere without dots beside the product vanishes. -/
theorem sphereBeside_zero_mem (T : DisorientedSmoothing) :
    (sphereBeside T 0 : Free.of R T ⟶ _) ∈ relationSpan (relations R ω) _ _ := by
  let X := DisorientedSurface.product T
  let ρ : PEmpty → X.Region := PEmpty.elim
  let _ : Fintype X.Region := Fintype.ofFinite _
  let _ : Fintype sphere.Region := (inferInstance : Fintype Unit)
  let M := X.addSphere 0
  have hf : ((X.puncture ρ).comp (sphere.insertPicture T)).IsHomeomorphic M := by
    refine X.puncture_comp_picture ρ sphere (M := M) id PEmpty.elim inl some (fun _ => none)
      (fun r : Option X.Region => r.elim (inr ()) inl) (fun _ => rfl) ?_ (fun _ => rfl)
      (fun r => by rcases r with _ | r <;> rfl) (fun p => by rcases p with c | c | z <;> rfl)
      (fun k => k.elim) (fun z => z.elim) (fun a => by rcases a with x | u <;> rfl) ?_ ?_
    · rintro (z | z)
      exacts [rfl, z.elim]
    · rintro (_ | r)
      · refine Eq.trans ?_ (congrArg₂ (· + ·) (Finset.sum_eq_zero fun x _ =>
          if_neg (Option.some_ne_none x)) (Fintype.sum_unique (ι := Unit) _)).symm
        exact ((zero_add _).trans (if_pos rfl)).symm
      · refine Eq.trans ?_ (congrArg₂ (· + ·)
          ((Finset.sum_eq_single r (fun x _ hx => if_neg fun e => hx (Option.some_injective _ e))
            (fun h => absurd (Finset.mem_univ r) h)).trans (if_pos rfl))
          (Finset.sum_eq_zero (s := Finset.univ) fun (_ : Unit) _ =>
            if_neg (Option.some_ne_none r).symm)).symm
        simp [M, addSphere, ρ]
    · rintro (_ | r)
      · refine Eq.trans ?_ (congrArg₂ (· + ·) (Finset.sum_eq_zero fun x _ =>
          if_neg (Option.some_ne_none x)) (Fintype.sum_unique (ι := Unit) _)).symm
        exact ((zero_add _).trans (if_pos rfl)).symm
      · refine Eq.trans ?_ (congrArg₂ (· + ·)
          ((Finset.sum_eq_single r (fun x _ hx => if_neg fun e => hx (Option.some_injective _ e))
            (fun h => absurd (Finset.mem_univ r) h)).trans (if_pos rfl))
          (Finset.sum_eq_zero (s := Finset.univ) fun (_ : Unit) _ =>
            if_neg (Option.some_ne_none r).symm)).symm
        exact (add_zero _).symm
  have h := comp_glue_mem (T := T) (mem_relations_sphere (R := R) (ω := ω)) (single (X.puncture ρ))
  rw [show glueRelation T (⟨_, Finsupp.single sphere 1⟩ : LocalCombination R) =
    single (sphere.insertPicture T) from Finsupp.mapDomain_single] at h
  exact Eq.mp (congrArg (· ∈ _) (single_comp hf)) h

/-- **Delooping before genus three is evaluated**: a disc without dots glued on a disc with one is
the identity, on one without dots or on two with one each it is zero, and the two ways of putting
one dot on discs make the cylinder. -/
theorem deloop_mem (T : DisorientedSmoothing) :
    (∀ p q : Bool, (single (cupBeside T (if p then 1 else 0)) : Free.of R T ⟶ _) ≫
        single (capBeside T (if q then 1 else 0)) - (if p = q then 0 else 𝟙 _) ∈
      relationSpan (relations R ω) _ _) ∧
    (cylinder T : Free.of R (withCircle T) ⟶ _) ∈ relationSpan (relations R ω) _ _ := by
  refine ⟨fun p q => ?_, cylinder_mem T mem_relations_neck⟩
  rw [cup_comp_cap]
  cases p <;> cases q
  · simpa using sphereBeside_zero_mem T
  · simpa using sphereBeside_one_sub_mem T mem_relations_dottedSphere
  · simpa using sphereBeside_one_sub_mem T mem_relations_dottedSphere
  · simpa using sphereBeside_two_mem T mem_relations_dottedSphere mem_relations_neck

/-- **A double torus is zero before genus three is evaluated**, the least case of Lemma 2.1 (3)
after the sphere. -/
theorem doubleTorus_mem :
    (single (addHandle (addHandle sphere ()) ()) :
        Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty) ∈
      relationSpan (relations R ω) _ _ := by
  let E := DisorientedSmoothing.empty
  let _ : IsEmpty (DisorientedSurface.product E).Region :=
    inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty × Bool))
  let _ : IsEmpty (DisorientedSurface.product E).Seam :=
    inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))
  have hs : ((DisorientedSurface.product E).addSphere 2).IsHomeomorphic
      (sphere.withDots fun _ => 2) :=
    ⟨Equiv.equivOfIsEmpty (DisorientedSurface.product E).Seam PEmpty,
      { toFun := fun _ : Option (DisorientedSurface.product E).Region => ()
        invFun := fun _ => none
        left_inv := fun r => by rcases r with _ | r; exacts [rfl, isEmptyElim r]
        right_inv := fun _ => rfl }, fun m => isEmptyElim m, fun p => rfl,
      fun r => by rcases r with _ | r; exacts [rfl, isEmptyElim r],
      fun r => by rcases r with _ | r; exacts [rfl, isEmptyElim r]⟩
  have h2 : (single (sphere.withDots fun _ => 2) : Free.of R E ⟶ Free.of R E) ∈
      relationSpan (relations R ω) _ _ :=
    single_congr (R := R) hs ▸ sphereBeside_two_mem E mem_relations_dottedSphere mem_relations_neck
  have step : ∀ d : ℕ,
      (single ((addHandle sphere ()).withDots fun _ => d) : Free.of R E ⟶ Free.of R E) -
        single (sphere.withDots fun _ => d + 1) - single (sphere.withDots fun _ => d + 1) ∈
          relationSpan (relations R ω) _ _ := fun d => by
    have h := addHandle_sub_mem (mem_relations_neck (R := R) (ω := ω))
      (sphere.withDots fun _ => d) ()
    rw [show (sphere.withDots fun _ => d).addDot () = sphere.withDots fun _ => d + 1 from
      congrArg sphere.withDots (funext fun r => congrArg (d + ·) (if_pos (Subsingleton.elim
        (α := Unit) r ())))] at h
    exact h
  have h₁ := addHandle_sub_mem (mem_relations_neck (R := R) (ω := ω)) (addHandle sphere ()) ()
  have e : (addHandle sphere ()).addDot () = (addHandle sphere ()).withDots fun _ => 1 :=
    congrArg (addHandle sphere ()).withDots (funext fun r => congrArg (0 + ·)
      (if_pos (Subsingleton.elim (α := Unit) r ())))
  rw [e] at h₁
  convert add_mem (add_mem h₁ (add_mem (step 1) (step 1)))
    (add_mem (add_mem h2 h2) (add_mem h2 h2)) using 1
  abel

variable [Invertible (2 : R)]

variable (R) in
/-- The undotted relations with halved handles, genus three left out: a sphere, a torus less two,
the neck, the three fringe relations, and what a dot is and costs across a seam. -/
abbrev undotted (ω : Rˣ) : Set (LocalCombination R) :=
  {⟨DisorientedSmoothing.empty, Finsupp.single sphere 1⟩, torusRelation, halvedNeck,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (seamDisc true) 1 - Finsupp.single disc (ω : R)⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (seamDisc false) 1 - Finsupp.single disc ((ω⁻¹ : Rˣ) : R)⟩,
    ⟨fourMarks, Finsupp.single facingSeams 1 - Finsupp.single turnedSeams ((ω⁻¹ : Rˣ) : R)⟩,
    dotAsHandle,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single ((seamDisc true).withDots fun r : Bool => if r then 1 else 0) 1 -
        Finsupp.single ((seamDisc true).withDots fun r : Bool => if r then 0 else 1)
          (((ω⁻¹ : Rˣ) : R) ^ 2)⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single ((seamDisc false).withDots fun r : Bool => if r then 0 else 1) 1 -
        Finsupp.single ((seamDisc false).withDots fun r : Bool => if r then 1 else 0)
          (((ω⁻¹ : Rˣ) : R) ^ 2)⟩}

omit [Invertible (2 : R)]

/-- A relation on one circle whose first picture has a seam is not that of two dots. -/
theorem ne_twoDots [Nontrivial R] {P Q : DisorientedSurface (DisorientedSmoothing.ofCircles Unit)
      DisorientedSmoothing.empty} {a : R} (hP : Nat.card P.Seam = 1) (hQ : Q ≠ P) :
    (⟨DisorientedSmoothing.ofCircles Unit, Finsupp.single P 1 - Finsupp.single Q a⟩ :
      LocalCombination R) ≠ dots 2 := by
  intro h
  have hD : (disc.withDots fun _ => 2) ≠ P := fun e => by
    rw [← e] at hP
    change Nat.card PEmpty = 1 at hP
    simp at hP
  have e := congrArg (· P) (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  simp [Finsupp.single_eq_of_ne hQ.symm, Finsupp.single_eq_of_ne hD.symm] at e

/-- A local relation other than that of two dots holds, put anywhere, before genus three is
evaluated. -/
theorem glueRelation_mem {r : LocalCombination R} (hr : r ∈ localRelations R ω)
    (hne : Nontrivial R → r ≠ dots 2) (T : DisorientedSmoothing) :
    glueRelation T r ∈ relationSpan (relations R ω) _ _ := by
  rcases subsingleton_or_nontrivial R with h | h
  · rw [show glueRelation T r = 0 from Finsupp.ext fun _ => Subsingleton.elim _ _]
    exact zero_mem _
  · simpa using comp_glue_mem (T := T) (L := relations R ω) ⟨hr, hne h⟩ (𝟙 _)

variable [Invertible (2 : R)]

/-- **With two invertible the relations before genus three is evaluated are those of the undotted
theory**, a dot being half a handle. -/
theorem relationSpan_eq_halved (ω : Rˣ) (X Y : Free R DisorientedSmoothing) :
    relationSpan (relations R ω) X Y = relationSpan (undotted R ω) X Y := by
  have self : ∀ r ∈ undotted R ω, ∀ T, glueRelation T r ∈ relationSpan (undotted R ω) _ _ :=
    fun r hr T => by simpa using comp_glue_mem (T := T) hr (𝟙 _)
  have hd : (dotAsHandle : LocalCombination R) ∈ undotted R ω := by simp
  have ht : (torusRelation : LocalCombination R) ∈ undotted R ω := by simp
  have hn : (halvedNeck : LocalCombination R) ∈ undotted R ω := by simp
  have hk : (neck : LocalCombination R) ∈ relations R ω := mem_relations_neck
  have hhandle : ∀ {M : DisorientedSmoothing} (T : DisorientedSmoothing)
      (P : DisorientedSurface M DisorientedSmoothing.empty) (a : P.Region) (d : P.Region → ℕ),
      (∀ r, d r = P.dots r + if r = a then 1 else 0) →
      (single ((addHandle P a).insertPicture T) : Free.of R (T.disjointUnion M) ⟶ Free.of R T) -
          (2 : R) • single ((P.withDots d).insertPicture T) ∈
        relationSpan (relations R ω) _ _ := fun T P a d hdd => by
    have h := addHandle_sub_mem hk (P.insertPicture T) (inr a)
    rw [single_congr (addHandle_insertPicture P a T),
      single_congr (addDot_insertPicture P a d hdd T)] at h
    rwa [two_smul, ← sub_sub]
  refine le_antisymm (DotReplacement.relationSpan_le (fun r hr T => ?_) X Y)
    (DotReplacement.relationSpan_le (fun r hr T => ?_) X Y)
  · obtain ⟨hr, hne⟩ := hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact self _ (Set.mem_insert _ _) T
    · exact dottedSphere_mem hd ht T
    · exact absurd rfl hne
    · exact neck_mem hd hn T
    all_goals exact self _ (by simp) T
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using comp_glue_mem (T := T) (mem_relations_sphere (R := R) (ω := ω)) (𝟙 _)
    · have h₁ := hhandle T sphere () (fun _ => 1) (fun r => by cases r; simp [sphere])
      have h₂ := comp_glue_mem (T := T) (mem_relations_dottedSphere (R := R) (ω := ω)) (𝟙 _)
      rw [Category.id_comp, glueRelation_sub, one_smul] at h₂
      rw [glueRelation_sub]
      convert add_mem h₁ (Submodule.smul_mem _ (2 : R) h₂) using 1
      rw [smul_sub]
      abel
    · have h₁ := hhandle T discPair true (fun r : Bool => if r then 1 else 0)
        (fun r => by cases r <;> simp [discPair, discs])
      have h₂ := hhandle T discPair false (fun r : Bool => if r then 0 else 1)
        (fun r => by cases r <;> simp [discPair, discs])
      have h₃ := comp_glue_mem (T := T) hk (𝟙 _)
      have e : ∀ (A B : DisorientedSurface (DisorientedSmoothing.ofCircles Bool)
          DisorientedSmoothing.empty) (c : R),
          glueRelation T (⟨_, Finsupp.single tube 1 - Finsupp.single A c - Finsupp.single B c⟩ :
              LocalCombination R) =
            single (tube.insertPicture T) - c • single (A.insertPicture T) -
              c • single (B.insertPicture T) := fun A B c => by
        simp only [glueRelation, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
        exact congrArg₂ (· - ·) (congrArg (_ - ·) (finsuppSingle_eq_smul _ c))
          (finsuppSingle_eq_smul _ c)
      rw [Category.id_comp, e, one_smul, one_smul] at h₃
      rw [e]
      convert sub_mem (sub_mem h₃ (Submodule.smul_mem _ (⅟2 : R) h₁))
        (Submodule.smul_mem _ (⅟2 : R) h₂) using 1
      rw [smul_sub, smul_sub, smul_smul, smul_smul, invOf_mul_self, one_smul, one_smul]
      abel
    · exact glueRelation_mem (by simp [localRelations])
        (fun _ => ne_twoDots (by simp [seamDisc]) fun e => by
          have := congrArg (fun Y => Nat.card Y.Seam) e
          simp [seamDisc, disc, discs] at this) T
    · exact glueRelation_mem (by simp [localRelations])
        (fun _ => ne_twoDots (by simp [seamDisc]) fun e => by
          have := congrArg (fun Y => Nat.card Y.Seam) e
          simp [seamDisc, disc, discs] at this) T
    · exact glueRelation_mem (by simp [localRelations]) (fun _ h => by
        have := congrArg (fun r : LocalCombination R => Nat.card r.1.Source) h
        simp [DisorientedSmoothing.ofCircles] at this) T
    · have h := hhandle T disc () (fun _ => 1) (fun r => by cases r; simp [disc, discs])
      rw [glueRelation_sub]
      convert Submodule.smul_mem _ (-⅟2 : R) h using 1
      rw [neg_smul, smul_sub, smul_smul, invOf_mul_self, one_smul]
      abel
    · exact glueRelation_mem (by simp [localRelations])
        (fun _ => ne_twoDots (by simp [seamDisc, DisorientedSurface.withDots]) fun e => by
          have := congrArg (fun Y => ∑ᶠ r, (Y.dots r : ℤ) * Y.euler r) e
          simp [seamDisc, DisorientedSurface.withDots, finsum_eq_sum_of_fintype] at this) T
    · exact glueRelation_mem (by simp [localRelations])
        (fun _ => ne_twoDots (by simp [seamDisc, DisorientedSurface.withDots]) fun e => by
          have := congrArg (fun Y => ∑ᶠ r, (Y.dots r : ℤ) * Y.euler r) e
          simp [seamDisc, DisorientedSurface.withDots, finsum_eq_sum_of_fintype] at this) T

/-- **Setting genus three to zero gives the local relations**: with two invertible they span what
the others span with a closed surface of genus three put to zero. -/
theorem relationSpan_insert_genusThree (ω : Rˣ) (X Y : Free R DisorientedSmoothing) :
    relationSpan (insert ⟨DisorientedSmoothing.empty, Finsupp.single genusThree 1⟩
        (relations R ω)) X Y = relationSpan (localRelations R ω) X Y := by
  let G : LocalCombination R := ⟨DisorientedSmoothing.empty, Finsupp.single genusThree 1⟩
  refine le_antisymm (DotReplacement.relationSpan_le (fun r hr T => ?_) X Y) ?_
  · rcases hr with rfl | hr
    · rw [← HalvedHandles.relationSpan_eq]
      simpa using comp_glue_mem (T := T) (L := HalvedHandles.relations ω)
        (show G ∈ HalvedHandles.relations ω by simp [G, HalvedHandles.relations]) (𝟙 _)
    · simpa using comp_glue_mem (T := T) hr.1 (𝟙 _)
  · rw [← HalvedHandles.relationSpan_eq]
    refine DotReplacement.relationSpan_le (fun r hr T => ?_) X Y
    by_cases hG : r = G
    · subst hG
      simpa using comp_glue_mem (T := T) (L := insert G (relations R ω))
        (Set.mem_insert _ _) (𝟙 _)
    · have hmono : relationSpan (relations R ω) (Free.of R (T.disjointUnion r.1)) (Free.of R T) ≤
          relationSpan (insert G (relations R ω)) _ _ :=
        DotReplacement.relationSpan_le (fun s hs U => by
          simpa using comp_glue_mem (T := U) (Set.mem_insert_of_mem G hs) (𝟙 _)) _ _
      refine hmono ?_
      rw [relationSpan_eq_halved]
      have hu : r ∈ undotted R ω := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hG | simp
      simpa using comp_glue_mem (T := T) hu (𝟙 _)

end FurtherTheory.UnevaluatedGenusThree

end
