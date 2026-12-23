/-
Gradings and types of numbered pointed diagrams and of official Heegaard diagrams of links.
-/
import Canon.Lemmas.Links2.LinkFloer.Basepoints
import Canon.Lemmas.Links2.Proofs.LinkFloer.Diagram
import Canon.Published2.LinkFloer.Grading

/-!
# Relative gradings and types of numbered diagrams

The proofs number the basepoints of a diagram of a link in pairs and say by a function `comp` on
which component each pair lies.  Their relative gradings are the official ones, and their
equivalence up to shifts is the official relation of having the same type, once some numbering of
the basepoints is allowed for.

## Main definitions

* `Published2.Links.LinkFloerDiagram.numbered`: the official diagram with the numbering of a
  numbered diagram.
* `Published2.Links.LinkFloerDiagram.IsDistribution`: the pairs lie on the components given by
  `comp`.
* `Published2.Links.LinkFloerDiagram.renumber`: a numbered diagram with another numbering.

## Main results

* `Published2.Links.LinkFloerDiagram.isRelativeGrading_iff`: the relative gradings agree.
* `Published2.Links.LinkFloerDiagram.haveSameType_iff`: the types agree.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Link
open scoped Manifold ContDiff
open Published2.LinkFloer (LinkDiagram HaveSameType)

noncomputable section

namespace Published2.Links.LinkFloerDiagram

variable {k l r r' : ℕ}

/-- The official diagram on the same points as a numbered diagram whose further points are a second
family of basepoints.  Both families are numbered as there. -/
abbrev numbered (P : LinkPointed k) (h : HasSecondFamily P) : LinkDiagram where
  toPointedDiagram :=
    { P.D with
      k := k
      d_add_one := by rw [P.D.d_add_one, P.k_eq]
      w := P.w
      w_injective := P.w_injective
      w_notMem := fun m => w_numbering P m ▸ P.D.w_notMem _
      lower_component := fun p hp => ((numbering P).existsUnique_congr fun {m} => by
        rw [w_numbering]).2 (P.D.lower_component p hp)
      upper_component := fun p hp => ((numbering P).existsUnique_congr fun {m} => by
        rw [w_numbering]).2 (P.D.upper_component p hp) }
  z := P.z
  basepoint_injective := h.injective
  lower_component_z := h.lower
  upper_component_z := h.upper

/-- Every official diagram arises from a numbered diagram. -/
theorem numbered_ofLinkDiagram (D : LinkDiagram) :
    numbered (ofLinkDiagram D (Equiv.refl _)) (hasSecondFamily_ofLinkDiagram D _) = D :=
  rfl

/-- The pairs of basepoints lie on the components of the link that `comp` says, when the components
are numbered by `e`. -/
structure IsDistribution (P : LinkPointed k) (h : HasSecondFamily P) (comp : Fin k → Fin r)
    (e : (numbered P h).Component ≃ Fin r) : Prop where
  /-- The component of the basepoint `w i`. -/
  w : ∀ i : Fin k, e ((numbered P h).componentOfW i) = comp i
  /-- The component of the basepoint `z i`. -/
  z : ∀ i : Fin k, e ((numbered P h).componentOfZ i) = comp i

section Grading

variable {P : LinkPointed k} {h : HasSecondFamily P} {comp : Fin k → Fin r}
  {e : (numbered P h).Component ≃ Fin r}

/-- The differences of the Alexander gradings are the official ones. -/
theorem alexanderDifference_eq (he : IsDistribution P h comp e) (nw nz : Fin k → ℤ)
    (κ : (numbered P h).Component) :
    alexanderDifference comp nw nz (e κ) = (numbered P h).alexanderDifference nw nz κ := by
  classical
  have hw : ∀ i, (numbered P h).componentOfW i = κ ↔ comp i = e κ := fun i => by
    rw [← he.w i, e.apply_eq_iff_eq]
  have hz : ∀ i, (numbered P h).componentOfZ i = κ ↔ comp i = e κ := fun i => by
    rw [← he.z i, e.apply_eq_iff_eq]
  simp only [alexanderDifference, LinkDiagram.alexanderDifference, hw, hz, Finset.sum_sub_distrib,
    Int.cast_sub]
  refine congrArg₂ _ ((Int.cast_sum _ _).symm.trans ?_) ((Int.cast_sum _ _).symm.trans ?_) <;>
    congr!

/-- The relative gradings of a numbered diagram are the official ones of the diagram. -/
theorem isRelativeGrading_iff (he : IsDistribution P h comp e) {M : P.D.Generator → ℤ}
    {A : P.D.Generator → Fin r → ℚ} :
    P.IsRelativeGrading comp M A ↔
      (numbered P h).IsRelativeGrading M fun x κ => A x (e κ) := by
  classical
  constructor
  · refine fun H => ⟨?_, fun x y φ nw nz hw hz κ => ?_⟩
    · rintro x y _ ⟨φ, μ, nw, hμ, hn, rfl⟩
      exact H.1 x y φ μ nw hμ hn
    · exact (H.2 x y φ (e κ) nw nz (fun i _ => hw i) fun i _ => hz i).trans
        (alexanderDifference_eq he nw nz κ)
  · refine fun H => ⟨fun x y φ μ nw hμ hn => H.maslov_sub x y _ ⟨φ, μ, nw, hμ, hn, rfl⟩,
      fun x y φ j nw nz hw hz => ?_⟩
    obtain ⟨κ, rfl⟩ := e.surjective j
    have hoff : ∀ i, P.z i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) :=
      (numbered P h).z_notMem
    choose mw hmw using fun i => CLS.exists_hasClassMultiplicity
      (notMem_of_mem_offCurves (P.w_mem_offCurves i)).1
      (notMem_of_mem_offCurves (P.w_mem_offCurves i)).2 φ
    choose mz hmz using fun i => CLS.exists_hasClassMultiplicity
      (notMem_of_mem_offCurves (hoff i)).1 (notMem_of_mem_offCurves (hoff i)).2 φ
    have key := H.alexander_sub x y φ (fun i => if comp i = e κ then nw i else mw i)
      (fun i => if comp i = e κ then nz i else mz i) (fun i => ?_) (fun i => ?_) κ
    · refine key.trans ((alexanderDifference_eq he _ _ κ).symm.trans
        (Finset.sum_congr rfl fun i hi => ?_))
      simp only [if_pos (Finset.mem_filter.1 hi).2]
    · split_ifs with hi
      exacts [hw i hi, hmw i]
    · split_ifs with hi
      exacts [hz i hi, hmz i]

end Grading

section SameType

/-- A numbered diagram with another numbering of the pairs of points. -/
abbrev renumber (Q : LinkPointed l) (ρ : Fin k ≃ Fin l) : LinkPointed k where
  D := Q.D
  w := Q.w ∘ ρ
  z := Q.z ∘ ρ
  w_injective := Q.w_injective.comp ρ.injective
  range_w := (ρ.surjective.range_comp _).trans Q.range_w

/-- Renumbering the pairs and the components does not change the relative gradings. -/
theorem isRelativeGrading_renumber_iff {Q : LinkPointed l} {ρ : Fin k ≃ Fin l}
    {comp : Fin k → Fin r} {comp' : Fin l → Fin r'} {s : Fin r ≃ Fin r'}
    (hs : ∀ i, s (comp i) = comp' (ρ i)) {M : Q.D.Generator → ℤ} {A : Q.D.Generator → Fin r' → ℚ} :
    (renumber Q ρ).IsRelativeGrading comp M (fun x j => A x (s j)) ↔
      Q.IsRelativeGrading comp' M A := by
  have hm : ∀ (μ : ℤ) (n : Fin l → ℤ), maslovDifference μ (n ∘ ρ) = maslovDifference μ n :=
    fun μ n => congrArg (μ - 2 * ·) (ρ.sum_comp n)
  have ha : ∀ (nw nz : Fin l → ℤ) (j : Fin r),
      alexanderDifference comp (nw ∘ ρ) (nz ∘ ρ) j = alexanderDifference comp' nw nz (s j) :=
    fun nw nz j => Finset.sum_equiv ρ (fun i => by simp [← hs]) fun i _ => rfl
  constructor
  · refine fun H => ⟨fun x y φ μ nw hμ hn => ?_, fun x y φ j nw nz hw hz => ?_⟩
    · exact (H.1 x y φ μ (nw ∘ ρ) hμ fun i => hn (ρ i)).trans (hm μ nw)
    · obtain ⟨j, rfl⟩ := s.surjective j
      exact (H.2 x y φ j (nw ∘ ρ) (nz ∘ ρ) (fun i hi => hw _ (by rw [← hs, hi]))
        fun i hi => hz _ (by rw [← hs, hi])).trans (ha nw nz j)
  · have hn : ∀ n : Fin k → ℤ, (n ∘ ρ.symm) ∘ ρ = n := fun n =>
      funext fun i => congrArg n (ρ.symm_apply_apply i)
    refine fun H => ⟨fun x y φ μ nw hμ hw => ?_, fun x y φ j nw nz hw hz => ?_⟩
    · rw [← hn nw, hm]
      refine H.1 x y φ μ _ hμ (ρ.forall_congr_right.1 fun i => ?_)
      rw [Function.comp_apply, ρ.symm_apply_apply]
      exact hw i
    · rw [← hn nw, ← hn nz, ha]
      refine H.2 x y φ (s j) _ _ (ρ.forall_congr_right.1 fun i hi => ?_)
        (ρ.forall_congr_right.1 fun i hi => ?_) <;>
      rw [Function.comp_apply, ρ.symm_apply_apply]
      · exact hw i (s.injective ((hs i).trans hi))
      · exact hz i (s.injective ((hs i).trans hi))

/-- A filtered complex stays one when the index set of the filtration is renamed. -/
theorem isFilteredComplex_rename {R σ ι κ V : Type*} [CommRing R] [AddCommGroup V]
    [Module (MvPolynomial σ R) V] (e : ι ≃ κ) {g : σ → ι → ℚ} {grade : ℤ → AddSubgroup V}
    {level : (ι → ℚ) → Submodule (MvPolynomial σ R) V} {d : V →ₗ[MvPolynomial σ R] V}
    (h : Grid.IsFilteredComplex g grade level d) :
    Grid.IsFilteredComplex (fun i => g i ∘ e.symm) grade (fun s => level (s ∘ e)) d where
  weight_nonneg i j := h.weight_nonneg i (e.symm j)
  grade_isInternal := h.grade_isInternal
  C_smul_mem_grade := h.C_smul_mem_grade
  X_smul_mem_grade := h.X_smul_mem_grade
  level_mono s t hst := h.level_mono _ _ fun i => hst (e i)
  X_smul_mem_level i s m hm := by
    have hi : (s - g i ∘ e.symm) ∘ e = s ∘ e - g i := funext fun j => by simp
    rw [hi]
    exact h.X_smul_mem_level i _ m hm
  exists_level_eq_top := h.exists_level_eq_top.imp' (· ∘ e.symm) fun s₀ hs s hst =>
    hs _ fun i => by simpa using hst (e i)
  level_le_iSup_inf_grade s := h.level_le_iSup_inf_grade _
  d_mem_level s := h.d_mem_level _
  d_mem_grade := h.d_mem_grade
  d_comp_d := h.d_comp_d

/-- The levels of the Alexander filtration when the components are renamed. -/
theorem alexanderLevel_rename {ι κ G : Type*} [DecidableEq ι] [DecidableEq κ] {comp : Fin k → ι}
    (e : ι ≃ κ) (A : G → ι → ℚ) :
    (alexanderLevel (e ∘ comp) fun x => A x ∘ e.symm) = fun s => alexanderLevel comp A (s ∘ e) := by
  ext s c
  simp only [MinusLaws.mem_alexanderLevel_iff]
  exact forall_congr' fun x => forall₂_congr fun m _ => by
    rw [← e.forall_congr_right]
    simp

/-- An equivalence of filtered complexes stays one when the components are renamed. -/
theorem filteredHomotopyEquivalent_rename {ι κ G G' : Type*} [DecidableEq ι] [DecidableEq κ]
    {comp : Fin k → ι} {comp' : Fin k → κ} (e : ι ≃ κ) (he : ∀ i, e (comp i) = comp' i)
    {M : G → ℤ} {A : G → ι → ℚ} {M' : G' → ℤ} {A' : G' → ι → ℚ}
    {δ : (G →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
      (G →₀ MvPolynomial (Fin k) (ZMod 2))}
    {δ' : (G' →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin k) (ZMod 2))}
    (h : FilteredHomotopyEquivalent (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) δ (maslovPiece M') (alexanderLevel comp A') δ') :
    FilteredHomotopyEquivalent (fun i : Fin k => Pi.single (comp' i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp' fun x => A x ∘ e.symm) δ (maslovPiece M')
      (alexanderLevel comp' fun x => A' x ∘ e.symm) δ' := by
  obtain rfl : e ∘ comp = comp' := funext he
  obtain ⟨hA, hB, φ, ψ, H, H', f1, g1, u1, v1, f2, g2, u2, v2, rest⟩ := h
  have hg : (fun i : Fin k => (Pi.single ((e ∘ comp) i) (1 : ℚ) : κ → ℚ)) =
      fun i => (Pi.single (comp i) (1 : ℚ) : ι → ℚ) ∘ e.symm := by
    funext i j
    simp [Pi.single_apply, e.symm_apply_eq]
  rw [hg, alexanderLevel_rename, alexanderLevel_rename]
  exact ⟨isFilteredComplex_rename e hA, isFilteredComplex_rename e hB, φ, ψ, H, H', f1, g1, u1, v1,
    fun s => f2 _, fun s => g2 _, fun s => u2 _, fun s => v2 _, rest⟩

/-- Two valid numbered diagrams have complexes of the same official type exactly when, after some
renumbering of the pairs of the second and some matching of the components, the proofs call them
equivalent up to shifts. -/
theorem haveSameType_iff {P : LinkPointed k} {hP : HasSecondFamily P} {comp : Fin k → Fin r}
    {e : (numbered P hP).Component ≃ Fin r} (he : IsDistribution P hP comp e)
    (vP : P.IsValid comp) {Q : LinkPointed l} {hQ : HasSecondFamily Q} {comp' : Fin l → Fin r'}
    {e' : (numbered Q hQ).Component ≃ Fin r'} (he' : IsDistribution Q hQ comp' e')
    (vQ : Q.IsValid comp') (J : P.Path) (J' : Q.Path) :
    HaveSameType (numbered P hP) (numbered Q hQ) J J' ↔
      ∃ (ρ : Fin k ≃ Fin l) (s : Fin r ≃ Fin r'), (∀ i, s (comp i) = comp' (ρ i)) ∧
        LinkPointed.AreRelativelyEquivalent comp P J (renumber Q ρ) J' := by
  classical
  have := P.D.finite_generator
  have := Q.D.finite_generator
  constructor
  · rintro ⟨ρ, c, M₀, A₀, M₀', A₀', hρ, g, g', F⟩
    obtain ⟨s, hsc⟩ : ∃ s : Fin r ≃ Fin r', ∀ j, s j = e' (c (e.symm j)) :=
      ⟨e.symm.trans (c.trans e'), fun _ => rfl⟩
    have hs : ∀ i, s (comp i) = comp' (ρ i) := fun i => by
      rw [hsc, ← he.w i, ← he'.w (ρ i), ← hρ i, e.symm_apply_apply]
    refine ⟨ρ, s, hs, fun M A hM M' A' hM' => ?_⟩
    have g₁ : P.IsRelativeGrading comp M₀ fun x => A₀ x ∘ e.symm :=
      (isRelativeGrading_iff he).2 (by simpa using g)
    have g₁' : Q.IsRelativeGrading comp' M₀' fun x => A₀' x ∘ e'.symm :=
      (isRelativeGrading_iff he').2 (by simpa using g')
    have h₁' : Q.IsRelativeGrading comp' M' fun x => A' x ∘ s.symm :=
      (isRelativeGrading_renumber_iff hs).1 (by simpa using hM')
    obtain ⟨a, b, rfl, rfl⟩ := g₁.exists_eq_shift vP hM
    obtain ⟨a', b', rfl, hA'⟩ := g₁'.exists_eq_shift vQ h₁'
    refine ⟨a - a', b - b' ∘ s, ?_⟩
    have hM₁ : (fun x => M₀' x - a' - (a - a')) = fun x => M₀' x - a := funext fun x => by ring
    have hA₁ : (fun x => A' x - (b - b' ∘ s)) = fun x => (fun κ => A₀' x (c κ)) ∘ e.symm - b := by
      funext x j
      have h : A' x j = A₀' x (e'.symm (s j)) - b' (s j) := by
        simpa using congrFun (congrFun hA' x) (s j)
      rw [hsc, e'.symm_apply_apply] at h
      simp only [Pi.sub_apply, Function.comp_apply, h, hsc]
      ring
    beta_reduce
    rw [hM₁, hA₁]
    exact (filteredHomotopyEquivalent_rename e he.w F).shift a b
  · rintro ⟨ρ, s, hs, H⟩
    obtain ⟨M, A, hM⟩ := vP.gradings
    obtain ⟨M', A', hM'⟩ := vQ.gradings
    obtain ⟨a, b, F⟩ := H M A hM M' (fun x j => A' x (s j))
      ((isRelativeGrading_renumber_iff hs).2 hM')
    refine ⟨ρ, e.trans (s.trans e'.symm), M, fun x κ => A x (e κ), fun x => M' x - a,
      fun x κ => A' x (e' κ) - b (s.symm (e' κ)), fun i => ?_, (isRelativeGrading_iff he).1 hM,
      (isRelativeGrading_iff he').1 (hM'.shift a (b ∘ s.symm)), ?_⟩
    · exact e'.symm_apply_eq.2 (((congrArg s (he.w i)).trans (hs i)).trans (he'.w (ρ i)).symm)
    · have hA₁ : (fun x κ => A' x (e' (e.trans (s.trans e'.symm) κ)) -
          b (s.symm (e' (e.trans (s.trans e'.symm) κ)))) =
            fun x => ((fun j => A' x (s j)) - b) ∘ e :=
        funext fun x => funext fun κ => by simp
      beta_reduce
      rw [hA₁]
      exact filteredHomotopyEquivalent_rename e.symm (fun i => e.symm_apply_eq.2 (he.w i).symm) F

end SameType

end Published2.Links.LinkFloerDiagram
