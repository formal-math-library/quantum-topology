import Canon.HigherCat.CompleteSegalSpace
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.InvertibleTriangle
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FibreRebase
import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.TrivialFibration
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Completeness by lifting

In a simplicial space whose restrictions to horns and spines of triangles are fibrations, the
second a trivial one, the space of triangles with degenerate long side maps to the space of arrows
by a fibration, trivial over the degenerate arrows.  A pair of such triangles with a common side
exhibits this side as invertible, and every invertible arrow is, up to a path, such a side.  Hence
the simplicial space is complete exactly when this space of pairs maps to the space of objects by
a trivial fibration.

## Main results

* `HigherFusion.isCompleteSegalSpace_iff_rlp_retractionsBase`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat

universe u

namespace HigherFusion

/-- A commutative square is a pullback if cones over it lift and maps into its corner are
determined by their two components. -/
theorem isPullback_of_lift {P X Y Z : SSet.{u}} {k : P ⟶ X} {l : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : k ≫ f = l ≫ g)
    (hlift : ∀ (W : SSet.{u}) (a : W ⟶ X) (b : W ⟶ Y), a ≫ f = b ≫ g →
      ∃ c : W ⟶ P, c ≫ k = a ∧ c ≫ l = b)
    (hext : ∀ (W : SSet.{u}) (c c' : W ⟶ P), c ≫ k = c' ≫ k → c ≫ l = c' ≫ l → c = c') :
    IsPullback k l f g := by
  choose c hc₁ hc₂ using hlift
  exact ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun x => c _ x.fst x.snd x.condition)
    (fun x => hc₁ _ _ _ x.condition) (fun x => hc₂ _ _ _ x.condition)
    (fun x m h₁ h₂ => hext _ _ _ (h₁.trans (hc₁ _ _ _ x.condition).symm)
      (h₂.trans (hc₂ _ _ _ x.condition).symm))⟩⟩

section Generic

variable {T E O Pc : SSet.{u}} {A C : T ⟶ E} {f₁ f₂ : E ⟶ O} {s : O ⟶ E}
  {p₁ p₂ : Pc ⟶ E} {h : T ⟶ Pc}

/-- The part of `T` over the identities in the first coordinate is the base change of the map to
pairs along the graph of `f₂ ≫ s`. -/
theorem isPullback_fst_graph (hP : IsPullback p₁ p₂ f₁ f₂) (hs : s ≫ f₁ = 𝟙 O)
    (h₁ : h ≫ p₁ = C) (h₂ : h ≫ p₂ = A) :
    IsPullback (pullback.fst C s) (pullback.fst C s ≫ A) h
      (hP.lift (f₂ ≫ s) (𝟙 E)
        (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])) := by
  subst h₁ h₂
  have w : (f₂ ≫ s) ≫ f₁ = 𝟙 E ≫ f₂ := by
    rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
  have outer : IsPullback (𝟙 E) f₂ f₂ (s ≫ f₁) := by
    rw [hs]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have bot : IsPullback (hP.lift (f₂ ≫ s) (𝟙 E) w) f₂ p₁ s := by
    refine IsPullback.of_right ?_ (hP.lift_fst _ _ _) hP.flip
    rwa [hP.lift_snd]
  have e : (pullback.fst (h ≫ p₁) s ≫ h ≫ p₂) ≫ f₂ = pullback.snd (h ≫ p₁) s := by
    have := congrArg (· ≫ f₁) (pullback.condition (f := h ≫ p₁) (g := s))
    simpa only [Category.assoc, hs, Category.comp_id, hP.w] using this
  refine IsPullback.of_bot ?_ ?_ bot
  · rw [e]
    exact IsPullback.of_hasPullback _ _
  · refine hP.hom_ext ?_ ?_
    · simp only [Category.assoc, hP.lift_fst]
      refine (pullback.condition (f := h ≫ p₁) (g := s)).trans ?_
      rw [← e]
      simp only [Category.assoc]
    · simp only [Category.assoc, hP.lift_snd, Category.comp_id]

/-- If restriction to pairs is a fibration, so is the second coordinate on the part of `T` over
the identities in the first. -/
theorem fibration_fst_comp (hP : IsPullback p₁ p₂ f₁ f₂) (hs : s ≫ f₁ = 𝟙 O) (h₁ : h ≫ p₁ = C)
    (h₂ : h ≫ p₂ = A) [Fibration h] : Fibration (pullback.fst C s ≫ A) :=
  fibration_of_isPullback (isPullback_fst_graph hP hs h₁ h₂)

end Generic

section Retractions

variable {T E O Ph Ps : SSet.{u}} {A C B : T ⟶ E} {e t : E ⟶ O} {s : O ⟶ E} {σ : E ⟶ T}
  {a₁ a₂ : Ph ⟶ E} {h : T ⟶ Ph} {b₁ b₂ : Ps ⟶ E} {k : T ⟶ Ps}

/-- The triangles whose long side and whose side `C` are both degenerate form a trivial fibration
over the objects. -/
theorem rlp_snd_retraction (hPh : IsPullback a₁ a₂ e e) (hPs : IsPullback b₁ b₂ t e)
    (hse : s ≫ e = 𝟙 O) (hst : s ≫ t = 𝟙 O) (hC : h ≫ a₁ = C) (hA : h ≫ a₂ = A)
    (kC : k ≫ b₁ = C) (kB : k ≫ b₂ = B) [Fibration h]
    (hk : (MorphismProperty.monomorphisms SSet.{u}).rlp k)
    (σA : σ ≫ A = 𝟙 E) (σB : σ ≫ B = 𝟙 E) (σC : σ ≫ C = e ≫ s) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd (pullback.fst A s ≫ C) s) := by
  let U := pullback C s
  let σU : E ⟶ U := pullback.lift σ e σC
  have hB : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.fst C s ≫ B) :=
    MorphismProperty.of_isPullback (isPullback_fst_graph hPs hst kC kB) hk
  have hσU : IsWeakEquivalence σU := by
    refine (isWeakEquivalence_of_rlp_monomorphisms hB).of_comp_right ?_
    rw [← Category.assoc, pullback.lift_fst, σB]
    exact isWeakEquivalence_id _
  have : Fibration (pullback.fst C s ≫ A) := fibration_fst_comp hPh hse hC hA
  have hUA : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.fst C s ≫ A) := by
    refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence (hσU.of_comp_left ?_)
    rw [← Category.assoc, pullback.lift_fst, σA]
    exact isWeakEquivalence_id _
  have hkey : ∀ {Z : SSet.{u}} (x y : Z ⟶ O) (a : Z ⟶ T), a ≫ A = x ≫ s → a ≫ C = y ≫ s →
      x = y := by
    intro Z x y a hx hy
    have hx' := congrArg (· ≫ e) hx
    have hy' := congrArg (· ≫ e) hy
    simp only [Category.assoc, hse, Category.comp_id] at hx' hy'
    rw [← hx', ← hy', ← hA, ← hC]
    simp only [Category.assoc, hPh.w]
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m : pullback (pullback.fst A s ≫ C) s ⟶ pullback C s,
      m ≫ pullback.fst C s = pullback.fst _ _ ≫ pullback.fst A s ∧
        m ≫ pullback.snd C s = pullback.snd _ _ :=
    ⟨_, pullback.lift_fst _ _ (by rw [Category.assoc, pullback.condition]),
      pullback.lift_snd _ _ _⟩
  have hxy : pullback.fst (pullback.fst A s ≫ C) s ≫ pullback.snd A s = pullback.snd _ _ :=
    hkey _ _ (pullback.fst _ _ ≫ pullback.fst A s)
      (by simp only [Category.assoc, pullback.condition])
      (by simp only [Category.assoc, pullback.condition])
  refine MorphismProperty.of_isPullback (f' := m) (g := pullback.fst C s ≫ A) (f := s)
    (isPullback_of_lift ?_ (fun W a b hab => ?_) fun W c c' h₀ h₁ => ?_) hUA
  · rw [reassoc_of% hm₁, pullback.condition (f := A) (g := s), reassoc_of% hxy]
  · have hb : a ≫ pullback.snd C s = b :=
      (hkey _ _ (a ≫ pullback.fst C s) (by simpa only [Category.assoc] using hab)
        (by simp only [Category.assoc, pullback.condition])).symm
    refine ⟨pullback.lift (pullback.lift (a ≫ pullback.fst C s) b
      (by simpa only [Category.assoc] using hab)) (a ≫ pullback.snd C s)
        (by simp only [Category.assoc, pullback.lift_fst_assoc, pullback.condition]), ?_, ?_⟩
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hm₁, pullback.lift_fst_assoc, pullback.lift_fst]
      · rw [Category.assoc, hm₂, pullback.lift_snd]
    · rw [pullback.lift_snd, hb]
  · refine pullback.hom_ext (pullback.hom_ext ?_ ?_) h₁
    · have := congrArg (· ≫ pullback.fst C s) h₀
      simpa only [Category.assoc, hm₁] using this
    · simpa only [Category.assoc, hxy] using h₁

end Retractions

/-- The fibre product of two maps trivial over a common part is trivial over that part. -/
theorem rlp_snd_fibreProduct {R R' E O : SSet.{u}} (p : R ⟶ E) (q : R' ⟶ E) (s : O ⟶ E)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd p s))
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd q s)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.snd (pullback.fst p q ≫ p) s) := by
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m : pullback (pullback.fst p q ≫ p) s ⟶ pullback p s,
      m ≫ pullback.fst p s = pullback.fst _ _ ≫ pullback.fst p q ∧
        m ≫ pullback.snd p s = pullback.snd _ _ :=
    ⟨_, pullback.lift_fst _ _ ((Category.assoc _ _ _).trans pullback.condition),
      pullback.lift_snd _ _ _⟩
  obtain ⟨m', hm₁', hm₂'⟩ : ∃ m' : pullback (pullback.fst p q ≫ p) s ⟶ pullback q s,
      m' ≫ pullback.fst q s = pullback.fst _ _ ≫ pullback.snd p q ∧
        m' ≫ pullback.snd q s = pullback.snd _ _ :=
    ⟨_, pullback.lift_fst _ _ ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.condition (f := p) (g := q)).symm).trans pullback.condition)),
      pullback.lift_snd _ _ _⟩
  have sq : IsPullback m' m (pullback.snd q s) (pullback.snd p s) := by
    refine isPullback_of_lift (hm₂'.trans hm₂.symm) (fun W a b hab => ?_)
      fun W c c' h₀ h₁ => ?_
    · have hpq : (b ≫ pullback.fst p s) ≫ p = (a ≫ pullback.fst q s) ≫ q := by
        simp only [Category.assoc, pullback.condition]
        exact ((reassoc_of% hab) s).symm
      have hps : pullback.lift _ _ hpq ≫ pullback.fst p q ≫ p = (b ≫ pullback.snd p s) ≫ s := by
        rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, pullback.condition]
      refine ⟨pullback.lift _ _ hps, ?_, ?_⟩ <;> refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hm₁', pullback.lift_fst_assoc, pullback.lift_snd]
      · rw [Category.assoc, hm₂', pullback.lift_snd, hab]
      · rw [Category.assoc, hm₁, pullback.lift_fst_assoc, pullback.lift_fst]
      · rw [Category.assoc, hm₂, pullback.lift_snd]
    · refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
      · simpa only [Category.assoc, hm₁] using congrArg (· ≫ pullback.fst p s) h₁
      · simpa only [Category.assoc, hm₁'] using congrArg (· ≫ pullback.fst q s) h₀
      · simpa only [Category.assoc, hm₂] using congrArg (· ≫ pullback.snd p s) h₁
  have e : pullback.snd (pullback.fst p q ≫ p) s = m ≫ pullback.snd p s :=
    hm₂.symm
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isPullback sq hq) hp

section SimplicialSpace

variable (X : SimplicialObject SSet.{u})

/-- Composites of structure maps of a simplicial space are determined by the composite maps of
finite ordinals. -/
theorem map_op_comp_eq {a b c b' : SimplexCategory} {f : b ⟶ c} {g : a ⟶ b} {f' : b' ⟶ c}
    {g' : a ⟶ b'} (h : g ≫ f = g' ≫ f') :
    X.map f.op ≫ X.map g.op = X.map f'.op ≫ X.map g'.op := by
  rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, h]

/-- The sources of the first edge and of the long edge of a triangle agree. -/
theorem δ_two_comp_δ_one : X.δ (2 : Fin 3) ≫ X.δ (1 : Fin 2) = X.δ 1 ≫ X.δ 1 :=
  map_op_comp_eq X (by ext i; fin_cases i; rfl)

/-- The targets of the last edge and of the long edge of a triangle agree. -/
theorem δ_zero_comp_δ_zero : X.δ (0 : Fin 3) ≫ X.δ (0 : Fin 2) = X.δ 1 ≫ X.δ 0 :=
  map_op_comp_eq X (by ext i; fin_cases i; rfl)

/-- The first edge of a triangle ends where the last one starts. -/
theorem δ_two_comp_δ_zero : X.δ (2 : Fin 3) ≫ X.δ (0 : Fin 2) = X.δ 0 ≫ X.δ 1 :=
  map_op_comp_eq X (by ext i; fin_cases i; rfl)

/-- Restriction of triangles to their two sides at the first vertex. -/
noncomputable def hornZeroMap : X _⦋2⦌ ⟶ pullback (X.δ (1 : Fin 2)) (X.δ (1 : Fin 2)) :=
  pullback.lift (X.δ 2) (X.δ 1) (δ_two_comp_δ_one X)

/-- Restriction of triangles to their two sides at the last vertex. -/
noncomputable def hornTwoMap : X _⦋2⦌ ⟶ pullback (X.δ (0 : Fin 2)) (X.δ (0 : Fin 2)) :=
  pullback.lift (X.δ 0) (X.δ 1) (δ_zero_comp_δ_zero X)

/-- Restriction of triangles to their two short sides. -/
noncomputable def spineMap : X _⦋2⦌ ⟶ pullback (X.δ (0 : Fin 2)) (X.δ (1 : Fin 2)) :=
  pullback.lift (X.δ 2) (X.δ 0) (δ_two_comp_δ_zero X)

/-- The triangles whose long side is degenerate, mapped to their first side. -/
noncomputable def firstRetractionSide : pullback (X.δ (1 : Fin 3)) (X.σ 0) ⟶ X _⦋1⦌ :=
  pullback.fst _ _ ≫ X.δ 2

/-- The triangles whose long side is degenerate, mapped to their second side. -/
noncomputable def secondRetractionSide : pullback (X.δ (1 : Fin 3)) (X.σ 0) ⟶ X _⦋1⦌ :=
  pullback.fst _ _ ≫ X.δ 0

/-- The pairs of triangles with degenerate long sides, such that the first side of the first is
the second side of the second. -/
noncomputable abbrev retractions : SSet.{u} :=
  pullback (firstRetractionSide X) (secondRetractionSide X)

/-- The common side of a pair of retraction triangles. -/
noncomputable def retractionsEdge : retractions X ⟶ X _⦋1⦌ :=
  pullback.fst _ _ ≫ firstRetractionSide X

/-- The source of the common side of a pair of retraction triangles. -/
noncomputable def retractionsBase : retractions X ⟶ X _⦋0⦌ :=
  retractionsEdge X ≫ X.δ 1

/-- The long edge of the first degeneracy of an edge is the edge. -/
theorem σ_zero_comp_δ_one : X.σ (0 : Fin 2) ≫ X.δ (1 : Fin 3) = 𝟙 _ := by
  exact X.δ_comp_σ_succ (i := (0 : Fin 2))

/-- The last edge of the first degeneracy of an edge is the edge. -/
theorem σ_zero_comp_δ_zero : X.σ (0 : Fin 2) ≫ X.δ (0 : Fin 3) = 𝟙 _ := by
  exact X.δ_comp_σ_self (i := (0 : Fin 2))

/-- The long edge of the second degeneracy of an edge is the edge. -/
theorem σ_one_comp_δ_one : X.σ (1 : Fin 2) ≫ X.δ (1 : Fin 3) = 𝟙 _ := by
  exact X.δ_comp_σ_self (i := (1 : Fin 2))

/-- The first edge of the second degeneracy of an edge is the edge. -/
theorem σ_one_comp_δ_two : X.σ (1 : Fin 2) ≫ X.δ (2 : Fin 3) = 𝟙 _ := by
  exact X.δ_comp_σ_succ (i := (1 : Fin 2))

/-- The first edge of the first degeneracy of an edge is degenerate at its source. -/
theorem σ_zero_comp_δ_two : X.σ (0 : Fin 2) ≫ X.δ (2 : Fin 3) = X.δ 1 ≫ X.σ 0 :=
  map_op_comp_eq X (by ext i; fin_cases i <;> rfl)

/-- The last edge of the second degeneracy of an edge is degenerate at its target. -/
theorem σ_one_comp_δ_zero : X.σ (1 : Fin 2) ≫ X.δ (0 : Fin 3) = X.δ 0 ≫ X.σ 0 :=
  map_op_comp_eq X (by ext i; fin_cases i <;> rfl)

/-- A degenerate edge starts at its point. -/
theorem σ_comp_source : X.σ (0 : Fin 1) ≫ X.δ (1 : Fin 2) = 𝟙 _ := by
  exact X.δ_comp_σ_succ (i := (0 : Fin 1))

/-- A degenerate edge ends at its point. -/
theorem σ_comp_target : X.σ (0 : Fin 1) ≫ X.δ (0 : Fin 2) = 𝟙 _ := by
  exact X.δ_comp_σ_self (i := (0 : Fin 1))

/-- The first side of the retractions is a fibration. -/
theorem fibration_firstRetractionSide [Fibration (hornZeroMap X)] :
    Fibration (firstRetractionSide X) :=
  fibration_fst_comp (C := X.δ 1) (A := X.δ 2) (h := hornZeroMap X)
    (IsPullback.of_hasPullback _ _).flip (σ_comp_source X) (pullback.lift_snd _ _ _)
    (pullback.lift_fst _ _ _)

/-- The second side of the retractions is a fibration. -/
theorem fibration_secondRetractionSide [Fibration (hornTwoMap X)] :
    Fibration (secondRetractionSide X) :=
  fibration_fst_comp (C := X.δ 1) (A := X.δ 0) (h := hornTwoMap X)
    (IsPullback.of_hasPullback _ _).flip (σ_comp_target X) (pullback.lift_snd _ _ _)
    (pullback.lift_fst _ _ _)

/-- The edge of the retractions is a fibration. -/
theorem fibration_retractionsEdge [Fibration (hornZeroMap X)] [Fibration (hornTwoMap X)] :
    Fibration (retractionsEdge X) := by
  have := fibration_firstRetractionSide X
  have := fibration_secondRetractionSide X
  have : Fibration (pullback.fst (firstRetractionSide X) (secondRetractionSide X)) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
  unfold retractionsEdge
  infer_instance

/-- Over the degenerate arrows the pairs of retraction triangles form a trivial fibration. -/
theorem rlp_snd_retractionsEdge [Fibration (hornZeroMap X)] [Fibration (hornTwoMap X)]
    (hk : (MorphismProperty.monomorphisms SSet.{u}).rlp (spineMap X)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.snd (retractionsEdge X) (X.σ 0)) :=
  rlp_snd_fibreProduct _ _ _
    (rlp_snd_retraction (h := hornZeroMap X) (k := spineMap X) (σ := X.σ 0)
      (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _) (σ_comp_source X)
      (σ_comp_target X) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hk (σ_zero_comp_δ_one X)
      (σ_zero_comp_δ_zero X) (σ_zero_comp_δ_two X))
    (rlp_snd_retraction (h := hornTwoMap X) (k := spineMap X) (σ := X.σ 1)
      (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _).flip (σ_comp_target X)
      (σ_comp_source X) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _) hk (σ_one_comp_δ_one X)
      (σ_one_comp_δ_two X) (σ_one_comp_δ_zero X))

variable {X}

/-- Two invertible arrows in one path component of the arrows are in one path component of the
invertible arrows. -/
theorem π₀_mk_invSpace_eq (hX : IsSegalSpace X) {a b : (invSpace X : SSet.{u}) _⦋0⦌}
    (h : SSet.π₀.mk (a.1 : (X _⦋1⦌) _⦋0⦌) = SSet.π₀.mk b.1) :
    SSet.π₀.mk a = SSet.π₀.mk b := by
  have := hX.1 1
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (X _⦋1⦌) h
  have hmem : e.edge ∈ (invSpace X).obj (op ⦋1⦌) := by
    intro i
    fin_cases i
    · have h₀ : (X _⦋1⦌).map (SimplexCategory.δ (1 : Fin 2)).op e.edge = a.1 := e.src_eq
      have hc : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by
        ext j; fin_cases j; rfl
      refine (congrArg (IsInvertible X) ?_).mpr (isInvertible_of_mem_invSpace a.2)
      exact (congrArg (fun c : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ =>
        (X _⦋1⦌).map c.op e.edge) hc).trans h₀
    · have h₁ : (X _⦋1⦌).map (SimplexCategory.δ (0 : Fin 2)).op e.edge = b.1 := e.tgt_eq
      have hc : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by
        ext j; fin_cases j; rfl
      refine (congrArg (IsInvertible X) ?_).mpr (isInvertible_of_mem_invSpace b.2)
      exact (congrArg (fun c : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ =>
        (X _⦋1⦌).map c.op e.edge) hc).trans h₁
  exact SSet.π₀.sound (SSet.Edge.mk (X := (invSpace X : SSet.{u})) ⟨e.edge, hmem⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq))

/-- The common side of a pair of retraction triangles is invertible. -/
theorem isInvertible_retractionsEdge (hX : IsSegalSpace X) (q : (retractions X) _⦋0⦌) :
    IsInvertible X ((retractionsEdge X).app (op ⦋0⦌) q) := by
  let c := fun (f : retractions X ⟶ pullback (X.δ (1 : Fin 3)) (X.σ 0)) =>
    (f ≫ (pullback.fst (X.δ (1 : Fin 3)) (X.σ 0))).app (op ⦋0⦌) q
  have hdeg : ∀ f : retractions X ⟶ pullback (X.δ (1 : Fin 3)) (X.σ 0),
      IsInvertible X ((X.δ 1).app (op ⦋0⦌) (c f)) := fun f => by
    have h := congrArg (fun g : retractions X ⟶ X _⦋1⦌ => g.app (op ⦋0⦌) q)
      (congrArg (f ≫ ·) (pullback.condition (f := X.δ (1 : Fin 3)) (g := X.σ 0)))
    exact (congrArg (IsInvertible X) h).mpr
      (isInvertible_degenerate X ((f ≫ pullback.snd _ _).app (op ⦋0⦌) q))
  exact isInvertible_of_triangles hX (c (pullback.fst _ _)) (c (pullback.snd _ _)) (hdeg _)
    (hdeg _) (congrArg SSet.π₀.mk (congrArg (fun g : retractions X ⟶ X _⦋1⦌ => g.app (op ⦋0⦌) q)
      (pullback.condition (f := firstRetractionSide X) (g := secondRetractionSide X))))

/-- Every invertible arrow is, up to a path, the common side of a pair of retraction triangles. -/
theorem exists_π₀_mk_retractionsEdge_eq (hX : IsSegalSpace X) [Fibration (hornZeroMap X)]
    [Fibration (hornTwoMap X)] [Fibration (X.δ (1 : Fin 2))]
    {f : (X _⦋1⦌) _⦋0⦌} (hf : IsInvertible X f) :
    ∃ q, SSet.π₀.mk ((retractionsEdge X).app (op ⦋0⦌) q) = SSet.π₀.mk f := by
  have := hX.1 1
  have := hX.1 2
  obtain ⟨⟨g, w, h₂, -, h₁⟩, ⟨g', w', -, h₀, h₁'⟩⟩ := hf
  have : Fibration (pullback.snd (X.δ (1 : Fin 2)) (X.δ (1 : Fin 2))) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : Fibration (X.δ (1 : Fin 3)) := by
    rw [show X.δ (1 : Fin 3) = hornZeroMap X ≫ pullback.snd _ _ from
      (pullback.lift_snd _ _ _).symm]
    infer_instance
  have := fibration_secondRetractionSide X
  have side : ∀ {x y z : (X _⦋0⦌) _⦋0⦌} {T : (compSpace X x y z) _⦋0⦌} {v : (X _⦋0⦌) _⦋0⦌},
      SSet.π₀.mk ((X.δ 1).app _ ((hoPullback.fst _ _).app _ T)) =
        SSet.π₀.mk ((X.σ 0).app _ v) →
      ∃ r : (pullback (X.δ (1 : Fin 3)) (X.σ 0)) _⦋0⦌,
        SSet.π₀.mk ((hoPullback.fst _ _).app _ T) =
          SSet.π₀.mk ((pullback.fst (X.δ (1 : Fin 3)) (X.σ 0)).app (op ⦋0⦌) r) := fun {x y z T v}
            h => by
    obtain ⟨S, hS, hTS⟩ := FusionFieldTheory.exists_π₀_mk_eq_of_fibration (X.δ 1) _ h
    let r : Δ[0] ⟶ pullback (X.δ (1 : Fin 3)) (X.σ 0) :=
      pullback.lift (SSet.const S) (SSet.const v) (by rw [SSet.const_comp, SSet.const_comp, hS])
    refine ⟨SSet.yonedaEquiv r, hTS.trans (congrArg SSet.π₀.mk ?_)⟩
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have π : ∀ {A B : SSet.{u}} (φ : A ⟶ B) {a b : A _⦋0⦌}, SSet.π₀.mk a = SSet.π₀.mk b →
      SSet.π₀.mk (φ.app _ a) = SSet.π₀.mk (φ.app _ b) := fun φ a b h => by
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, h]
  have fstEdge : ∀ e : (X _⦋1⦌) _⦋0⦌,
      (hoPullback.fst _ _).app (op ⦋0⦌) (mapSpace.ofEdge X e) = e := fun e =>
    (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const e)
  have fstId : ∀ x : (X _⦋0⦌) _⦋0⦌,
      (hoPullback.fst _ _).app (op ⦋0⦌) (mapSpace.idPoint X x) = (X.σ 0).app (op ⦋0⦌) x :=
    fun x => (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _)
  have long := (congrArg SSet.π₀.mk (hoPullback.map_fst_app _ _ _ _ _ _ w).symm).trans
    ((π _ h₁).trans (congrArg SSet.π₀.mk (fstId _)))
  have long' := (congrArg SSet.π₀.mk (hoPullback.map_fst_app _ _ _ _ _ _ w').symm).trans
    ((π _ h₁').trans (congrArg SSet.π₀.mk (fstId _)))
  obtain ⟨r, hr⟩ := side long
  obtain ⟨r', hr'⟩ := side long'
  have hfr : SSet.π₀.mk ((firstRetractionSide X).app _ r) = SSet.π₀.mk f :=
    ((π (X.δ 2) hr).symm.trans (congrArg SSet.π₀.mk
      (hoPullback.map_fst_app _ _ _ _ _ _ w).symm)).trans
      ((π _ h₂).trans (congrArg SSet.π₀.mk (fstEdge f)))
  have hfr' : SSet.π₀.mk ((secondRetractionSide X).app _ r') = SSet.π₀.mk f :=
    ((π (X.δ 0) hr').symm.trans
      (congrArg SSet.π₀.mk (hoPullback.map_fst_app _ _ _ _ _ _ w').symm)).trans
      ((π _ h₀).trans (congrArg SSet.π₀.mk (fstEdge f)))
  obtain ⟨r'', hr'', -⟩ := FusionFieldTheory.exists_π₀_mk_eq_of_fibration
    (secondRetractionSide X) r' (hfr'.trans hfr.symm)
  let q : Δ[0] ⟶ retractions X := pullback.lift (SSet.const r) (SSet.const r'')
    (by rw [SSet.const_comp, SSet.const_comp, hr''])
  refine ⟨SSet.yonedaEquiv q, Eq.trans (congrArg SSet.π₀.mk ?_) hfr⟩
  rw [← SSet.yonedaEquiv_comp, retractionsEdge, pullback.lift_fst_assoc, SSet.const_comp,
    SSet.yonedaEquiv_const]

/-- Completeness of a Segal space with lifting properties for horns and spines of triangles is
the lifting property of its pairs of retraction triangles over its objects. -/
theorem isCompleteSegalSpace_iff_rlp_retractionsBase (hX : IsSegalSpace X)
    [Fibration (hornZeroMap X)] [Fibration (hornTwoMap X)] [Fibration (X.δ (1 : Fin 2))]
    (hk : (MorphismProperty.monomorphisms SSet.{u}).rlp (spineMap X)) :
    IsCompleteSegalSpace X ↔
      (MorphismProperty.monomorphisms SSet.{u}).rlp (retractionsBase X) := by
  have := fibration_retractionsEdge X
  have : Fibration (retractionsBase X) := by unfold retractionsBase; infer_instance
  have := kanComplex_invSpace hX.1
  let p : retractions X ⟶ (invSpace X : SSet.{u}) :=
    SSet.Subcomplex.lift (retractionsEdge X)
      (range_le_invSpace _ (isInvertible_retractionsEdge hX))
  have hp : p ≫ (invSpace X).ι = retractionsEdge X := SSet.Subcomplex.lift_ι _ _
  have sqι : IsPullback (𝟙 _) p (retractionsEdge X) (invSpace X).ι :=
    isPullback_of_lift (by rw [hp, Category.id_comp])
      (fun W a b hab => ⟨a, Category.comp_id a,
        (cancel_mono (invSpace X).ι).1 (by rw [Category.assoc, hp, hab])⟩)
      (fun W c c' h _ => by simpa using h)
  have : Fibration p := fibration_of_isPullback sqι
  have sq : IsPullback (pullback.fst (retractionsEdge X) (X.σ 0))
      (pullback.snd (retractionsEdge X) (X.σ 0)) p (toInvSpace X) := by
    refine IsPullback.of_right ?_ ((cancel_mono (invSpace X).ι).1 ?_) sqι
    · rw [Category.comp_id]
      exact IsPullback.of_hasPullback _ _
    · rw [Category.assoc, Category.assoc, hp, toInvSpace, SSet.Subcomplex.lift_ι]
      exact pullback.condition
  let d : X _⦋0⦌ ⟶ retractions X := pullback.lift
    (pullback.lift (X.σ 0 ≫ X.σ 0) (𝟙 _)
      (by rw [Category.assoc, σ_zero_comp_δ_one, Category.comp_id, Category.id_comp]))
    (pullback.lift (X.σ 0 ≫ X.σ 1) (𝟙 _)
      (by rw [Category.assoc, σ_one_comp_δ_one, Category.comp_id, Category.id_comp]))
    (by
      rw [firstRetractionSide, secondRetractionSide, pullback.lift_fst_assoc,
        pullback.lift_fst_assoc, Category.assoc, Category.assoc, σ_zero_comp_δ_two,
        σ_one_comp_δ_zero, reassoc_of% σ_comp_source, reassoc_of% σ_comp_target])
  have hd : d ≫ retractionsEdge X = X.σ 0 := by
    rw [retractionsEdge, pullback.lift_fst_assoc, firstRetractionSide, pullback.lift_fst_assoc,
      Category.assoc, σ_zero_comp_δ_two, reassoc_of% σ_comp_source]
  have hdr : IsWeakEquivalence (d ≫ retractionsBase X) := by
    rw [retractionsBase, reassoc_of% hd, σ_comp_source]
    exact isWeakEquivalence_id _
  have hdp : d ≫ p = toInvSpace X := (cancel_mono (invSpace X).ι).1 (by
    rw [Category.assoc, hp, hd, toInvSpace, SSet.Subcomplex.lift_ι])
  have trivial_p : (∀ b, ∃ a, SSet.π₀.mk ((toInvSpace X).app (op ⦋0⦌) a) = SSet.π₀.mk b) →
      IsWeakEquivalence p := fun h => isWeakEquivalence_of_rlp_monomorphisms
    (rlp_monomorphisms_of_baseChange sq h (rlp_snd_retractionsEdge X hk))
  constructor
  · intro hc
    have hpw := trivial_p fun b => by
      obtain ⟨a, ha⟩ := hc.2.bijective_mapπ₀.2 (SSet.π₀.mk b)
      obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
      exact ⟨a, (SSet.mapπ₀_mk _ _).symm.trans ha⟩
    have hdw : IsWeakEquivalence d := hpw.of_comp_right (hdp ▸ hc.2)
    exact TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence (hdw.of_comp_left hdr)
  · intro hr
    have hdw : IsWeakEquivalence d :=
      (isWeakEquivalence_of_rlp_monomorphisms hr).of_comp_right hdr
    have hpw := trivial_p fun b => by
      obtain ⟨q, hq⟩ := exists_π₀_mk_retractionsEdge_eq hX (isInvertible_of_mem_invSpace b.2)
      obtain ⟨a, ha⟩ := hdw.bijective_mapπ₀.2 (SSet.π₀.mk q)
      obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
      refine ⟨a, ?_⟩
      rw [← hdp]
      refine (SSet.mapπ₀_mk _ _).symm.trans ?_
      have : SSet.mapπ₀ (d ≫ p) (SSet.π₀.mk a) = SSet.mapπ₀ p (SSet.π₀.mk q) := by
        rw [← ha, SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
        rfl
      refine this.trans ((SSet.mapπ₀_mk _ _).trans ?_)
      exact π₀_mk_invSpace_eq hX hq
    exact ⟨hX, hdp ▸ hdw.comp hpw⟩

end SimplicialSpace

end HigherFusion
