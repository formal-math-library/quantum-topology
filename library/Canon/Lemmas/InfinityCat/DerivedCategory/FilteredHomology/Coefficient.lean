import Mathlib.AlgebraicTopology.DoldKan.Decomposition
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.CategoryTheory.Elements

/-!
# The simplicial replacement of a coefficient system and its normalised complex

A coefficient system on a simplicial set `S` is a functor `G` on its category of simplices. It
has a simplicial replacement, in degree `n` the sum of the values of `G` at the `n`-simplices.
If `G` inverts the maps of simplices that keep the first vertex, the summands of the
non-degenerate simplices form a complex, degenerate faces read as zero, which is a retract of the
alternating face complex of the simplicial replacement.

## Main definitions

* `InfinityCat.FilteredHomology.replacement G`
* `InfinityCat.FilteredHomology.normalizedComplex G hG`

## Main results

* `InfinityCat.FilteredHomology.normalizedRetract`
-/

universe t v u

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology AlgebraicTopology.DoldKan

namespace InfinityCat.FilteredHomology

variable {A : Type u} [Category.{v} A] {S : SSet.{t}} (G : S.Elements ⥤ A)

/-- A coefficient system that inverts the maps of simplices keeping the first vertex. -/
def InvertsInitial : Prop :=
  ∀ ⦃x y : S.Elements⦄ (f : x ⟶ y), f.1.unop.toOrderHom 0 = 0 → IsIso (G.map f)

variable [∀ X, HasColimitsOfShape (Discrete (S.obj X)) A]

/-- The inclusion of the summand of a simplex. -/
noncomputable abbrev incl (X : SimplexCategoryᵒᵖ) (x : S.obj X) :
    G.obj (S.elementsMk X x) ⟶ ∐ fun y : S.obj X ↦ G.obj (S.elementsMk X y) :=
  Sigma.ι (fun y : S.obj X ↦ G.obj (S.elementsMk X y)) x

lemma map_incl' {x : S.Elements} {Y : SimplexCategoryᵒᵖ} {y : S.obj Y} (φ : x.1 ⟶ Y)
    (h : S.map φ x.2 = y) :
    G.map (CategoryOfElements.homMk x (S.elementsMk Y (S.map φ x.2)) φ rfl) ≫
        incl G Y (S.map φ x.2) =
      G.map (CategoryOfElements.homMk x (S.elementsMk Y y) φ h) ≫ incl G Y y := by
  subst h
  rfl

lemma map_incl {x y : S.Elements} (f : x ⟶ y) :
    G.map (CategoryOfElements.homMk x (S.elementsMk y.1 (S.map f.1 x.2)) f.1 rfl) ≫
        incl G y.1 (S.map f.1 x.2) = G.map f ≫ incl G y.1 y.2 :=
  map_incl' G (y := y.2) f.1 f.2

/-- The simplicial replacement of a coefficient system. -/
noncomputable def replacement : SimplicialObject A where
  obj X := ∐ fun x : S.obj X ↦ G.obj (S.elementsMk X x)
  map {X Y} φ := Sigma.desc fun x ↦
    G.map (CategoryOfElements.homMk (S.elementsMk X x) (S.elementsMk Y (S.map φ x)) φ rfl) ≫ incl G Y _
  map_id X := Sigma.hom_ext _ _ fun x ↦ by
    rw [Sigma.ι_desc, Category.comp_id]
    exact (map_incl G (𝟙 (S.elementsMk X x))).trans (by rw [G.map_id]; exact Category.id_comp _)
  map_comp {X Y Z} φ ψ := Sigma.hom_ext _ _ fun x ↦ by
    rw [Sigma.ι_desc, Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, ← Category.assoc,
      ← G.map_comp]
    exact map_incl G (CategoryOfElements.homMk (S.elementsMk X x) (S.elementsMk Y (S.map φ x)) φ rfl ≫
      CategoryOfElements.homMk (S.elementsMk Y (S.map φ x)) (S.elementsMk Z (S.map ψ (S.map φ x))) ψ rfl)

/-- The replacement on the summand of a simplex, along a map of simplices. -/
lemma incl_map {x y : S.Elements} (f : x ⟶ y) :
    incl G x.1 x.2 ≫ (replacement G).map f.1 = G.map f ≫ incl G y.1 y.2 :=
  (Sigma.ι_desc _ _).trans (map_incl G f)

/-- The summand of a simplex in the replacement. -/
noncomputable def summand {n : ℕ} (x : S _⦋n⦌) :
    G.obj (S.elementsMk (op ⦋n⦌) x) ⟶ (replacement G) _⦋n⦌ :=
  incl G (op ⦋n⦌) x

/-- The summands of the simplices jointly detect maps. -/
lemma replacement_hom_ext {n : ℕ} {Z : A} {f g : (replacement G) _⦋n⦌ ⟶ Z}
    (h : ∀ x : S _⦋n⦌, summand G x ≫ f = summand G x ≫ g) : f = g :=
  Sigma.hom_ext _ _ h

/-- The replacement along a map of simplices, on a summand. -/
lemma summand_map {m n : ℕ} {x : S _⦋n⦌} {y : S _⦋m⦌}
    (f : S.elementsMk (op ⦋n⦌) x ⟶ S.elementsMk (op ⦋m⦌) y) :
    summand G x ≫ (replacement G).map f.1 = G.map f ≫ summand G y :=
  incl_map G f

/-- A degeneracy on a summand. -/
lemma summand_σ {n : ℕ} (j : Fin (n + 1)) (x : S _⦋n⦌) :
    summand G x ≫ (replacement G).σ j = G.map (CategoryOfElements.homMk
      (S.elementsMk (op ⦋n⦌) x) (S.elementsMk (op ⦋n + 1⦌) (S.σ j x))
      (SimplexCategory.σ j).op rfl) ≫ summand G (S.σ j x) :=
  summand_map G (CategoryOfElements.homMk (S.elementsMk (op ⦋n⦌) x)
    (S.elementsMk (op ⦋n + 1⦌) (S.σ j x)) (SimplexCategory.σ j).op rfl)

/-- A face on a summand. -/
lemma summand_δ {n : ℕ} (i : Fin (n + 2)) (x : S _⦋n + 1⦌) :
    summand G x ≫ (replacement G).δ i = G.map (CategoryOfElements.homMk
      (S.elementsMk (op ⦋n + 1⦌) x) (S.elementsMk (op ⦋n⦌) (S.δ i x))
      (SimplexCategory.δ i).op rfl) ≫ summand G (S.δ i x) :=
  summand_map G (CategoryOfElements.homMk (S.elementsMk (op ⦋n + 1⦌) x)
    (S.elementsMk (op ⦋n⦌) (S.δ i x)) (SimplexCategory.δ i).op rfl)

variable {G}

/-- The summand of a degenerate simplex comes from a degeneracy. -/
lemma exists_summand_eq_comp_σ (hG : InvertsInitial G) {n : ℕ} {x : S _⦋n + 1⦌}
    (hx : x ∈ S.degenerate (n + 1)) :
    ∃ (j : Fin (n + 1)) (φ : G.obj (S.elementsMk (op ⦋n + 1⦌) x) ⟶ (replacement G) _⦋n⦌),
      summand G x = φ ≫ (replacement G).σ j := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hx
  obtain ⟨j, y, rfl⟩ := hx
  have h0 : (SimplexCategory.σ j).toOrderHom (0 : Fin (n + 2)) = 0 :=
    Fin.predAbove_right_zero (i := j)
  let f := CategoryOfElements.homMk (S.elementsMk (op ⦋n⦌) y)
      (S.elementsMk (op ⦋n + 1⦌) (S.σ j y)) (SimplexCategory.σ j).op rfl
  have : IsIso (G.map f) := hG f h0
  exact ⟨j, inv (G.map f) ≫ summand G y, by
    rw [Category.assoc, summand_σ, IsIso.inv_hom_id_assoc]⟩

variable (G) in
/-- The alternating face complex of the replacement. -/
noncomputable abbrev faceComplex [Preadditive A] : ChainComplex A ℕ :=
  AlternatingFaceMapComplex.obj (replacement G)

variable [Preadditive A] [∀ n, HasColimitsOfShape (Discrete (S.nonDegenerate n)) A]

variable (G) in
/-- The sum over the non-degenerate simplices. -/
noncomputable abbrev nondegSum (n : ℕ) : A :=
  ∐ fun x : S.nonDegenerate n ↦ G.obj (S.elementsMk (op ⦋n⦌) x.1)

open scoped Classical in
variable (G) in
/-- The projection onto the summands of the non-degenerate simplices. -/
noncomputable def nondegProj (n : ℕ) : (replacement G) _⦋n⦌ ⟶ nondegSum G n :=
  Sigma.desc fun x ↦ if h : x ∈ S.nonDegenerate n then
    Sigma.ι (fun x : S.nonDegenerate n ↦ G.obj (S.elementsMk (op ⦋n⦌) x.1)) ⟨x, h⟩ else 0

variable (G) in
/-- The inclusion of the summands of the non-degenerate simplices. -/
noncomputable def nondegIncl (n : ℕ) : nondegSum G n ⟶ (replacement G) _⦋n⦌ :=
  Sigma.desc fun x ↦ summand G x.1

variable (G) in
lemma summand_nondegProj_of_mem {n : ℕ} (x : S.nonDegenerate n) :
    summand G x.1 ≫ nondegProj G n =
      Sigma.ι (fun x : S.nonDegenerate n ↦ G.obj (S.elementsMk (op ⦋n⦌) x.1)) x :=
  (Sigma.ι_desc _ _).trans (dif_pos x.2)

variable (G) in
lemma summand_nondegProj_of_degenerate {n : ℕ} {x : S _⦋n⦌} (hx : x ∈ S.degenerate n) :
    summand G x ≫ nondegProj G n = 0 :=
  (Sigma.ι_desc _ _).trans (dif_neg fun h ↦ h hx)

variable (G) in
@[reassoc (attr := simp)]
lemma nondegIncl_nondegProj (n : ℕ) : nondegIncl G n ≫ nondegProj G n = 𝟙 _ :=
  Sigma.hom_ext _ _ fun x ↦ by
    rw [nondegIncl, Sigma.ι_desc_assoc, summand_nondegProj_of_mem, Category.comp_id]

variable (G) in
@[reassoc]
lemma σ_nondegProj {n : ℕ} (j : Fin (n + 1)) :
    (replacement G).σ j ≫ nondegProj G (n + 1) = 0 := replacement_hom_ext G fun x ↦ by
  rw [← Category.assoc, summand_σ, Category.assoc, summand_nondegProj_of_degenerate G (by
    rw [SSet.degenerate_eq_iUnion_range_σ]
    exact Set.mem_iUnion_of_mem j ⟨x, rfl⟩), comp_zero, comp_zero]

variable (G) in
/-- The projection does not see the normalisation. -/
@[reassoc]
lemma PInfty_nondegProj (n : ℕ) :
    (PInfty : faceComplex G ⟶ _).f n ≫ nondegProj G n = nondegProj G n := by
  rcases n with _ | n
  · rw [PInfty_f, P_f_0_eq]
    exact Category.id_comp _
  · have h : (Q (n + 1) : faceComplex G ⟶ _).f (n + 1) ≫ nondegProj G (n + 1) = 0 := by
      rw [decomposition_Q, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [Category.assoc]
      rw [σ_nondegProj, comp_zero, comp_zero]
    have h2 := P_add_Q_f (X := replacement G) (n + 1) (n + 1) =≫ nondegProj G (n + 1)
    rw [Preadditive.add_comp, h, add_zero, Category.id_comp] at h2
    exact h2

omit [Preadditive A] in
/-- Two maps out of the replacement agree if they do on non-degenerate simplices and after every
degeneracy. -/
lemma eq_of_nondeg (hG : InvertsInitial G) {n : ℕ} {Z : A}
    {f g : (replacement G) _⦋n⦌ ⟶ Z}
    (h : nondegIncl G n ≫ f = nondegIncl G n ≫ g)
    (hσ : ∀ (m : ℕ) (e : m + 1 = n) (j : Fin (m + 1)),
      (replacement G).σ j ≫ eqToHom (by rw [e]) ≫ f =
        (replacement G).σ j ≫ eqToHom (by rw [e]) ≫ g) : f = g := by
  refine replacement_hom_ext G fun x ↦ ?_
  by_cases hx : x ∈ S.nonDegenerate n
  · have := Sigma.ι (fun x : S.nonDegenerate n ↦ G.obj (S.elementsMk (op ⦋n⦌) x.1)) ⟨x, hx⟩ ≫= h
    rw [nondegIncl, Sigma.ι_desc_assoc, Sigma.ι_desc_assoc] at this
    exact this
  · rcases n with _ | n
    · simp at hx
    · obtain ⟨j, φ, hφ⟩ := exists_summand_eq_comp_σ hG
        ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).2 hx)
      have := φ ≫= hσ n rfl j
      simp only [eqToHom_refl, Category.id_comp] at this
      rw [hφ, Category.assoc, Category.assoc]
      exact this

@[reassoc]
lemma nondegProj_nondegIncl_PInfty (hG : InvertsInitial G) (n : ℕ) :
    nondegProj G n ≫ nondegIncl G n ≫ (PInfty : faceComplex G ⟶ _).f n =
      (PInfty : faceComplex G ⟶ _).f n := by
  refine eq_of_nondeg hG (nondegIncl_nondegProj_assoc G n _) fun m e j ↦ ?_
  subst e
  simp only [eqToHom_refl, Category.id_comp]
  rw [σ_nondegProj_assoc, zero_comp]
  exact (σ_comp_PInfty (replacement G) j).symm

variable (G) in
/-- The differential between the summands of non-degenerate simplices. -/
noncomputable def nondegD (n : ℕ) : nondegSum G (n + 1) ⟶ nondegSum G n :=
  nondegIncl G (n + 1) ≫ AlternatingFaceMapComplex.objD (replacement G) n ≫ nondegProj G n

omit [∀ n, HasColimitsOfShape (Discrete (S.nonDegenerate n)) A] in
lemma PInfty_comm_objD (n : ℕ) :
    (PInfty : faceComplex G ⟶ _).f (n + 1) ≫ AlternatingFaceMapComplex.objD (replacement G) n =
      AlternatingFaceMapComplex.objD (replacement G) n ≫ (PInfty : faceComplex G ⟶ _).f n := by
  have h := (PInfty : faceComplex G ⟶ _).comm (n + 1) n
  rw [AlternatingFaceMapComplex.obj_d_eq] at h
  exact h

@[reassoc]
lemma nondegD_incl_PInfty (hG : InvertsInitial G) (n : ℕ) :
    nondegD G n ≫ nondegIncl G n ≫ (PInfty : faceComplex G ⟶ _).f n =
      nondegIncl G (n + 1) ≫ (PInfty : faceComplex G ⟶ _).f (n + 1) ≫
        AlternatingFaceMapComplex.objD (replacement G) n := by
  rw [nondegD, Category.assoc, Category.assoc, nondegProj_nondegIncl_PInfty hG, PInfty_comm_objD]

lemma nondegD_nondegD (hG : InvertsInitial G) (n : ℕ) :
    nondegD G (n + 1) ≫ nondegD G n = 0 := by
  have h : ∀ m, nondegD G m = nondegIncl G (m + 1) ≫ (PInfty : faceComplex G ⟶ _).f (m + 1) ≫
      AlternatingFaceMapComplex.objD (replacement G) m ≫ nondegProj G m := fun m ↦ by
    rw [← nondegD_incl_PInfty_assoc hG, PInfty_nondegProj, nondegIncl_nondegProj,
      Category.comp_id]
  have hd := AlternatingFaceMapComplex.d_squared (replacement G) n
  rw [h n, nondegD_incl_PInfty_assoc hG, reassoc_of% hd, zero_comp, comp_zero, comp_zero]

/-- The normalised complex of a coefficient system: degenerate faces are read as zero. -/
noncomputable def normalizedComplex (hG : InvertsInitial G) : ChainComplex A ℕ :=
  ChainComplex.of (nondegSum G) (nondegD G) (nondegD_nondegD hG)

/-- The normalised complex is a retract of the alternating face complex of the replacement. -/
noncomputable def normalizedRetract (hG : InvertsInitial G) :
    Retract (normalizedComplex hG) (faceComplex G) where
  i := ChainComplex.ofHom (fun n ↦ nondegIncl G n ≫ (PInfty : faceComplex G ⟶ _).f n)
    fun n ↦ by
      simp only [normalizedComplex, ChainComplex.of_d, AlternatingFaceMapComplex.obj_d_eq]
      exact (Category.assoc _ _ _).trans (nondegD_incl_PInfty hG n).symm
  r := ChainComplex.ofHom (fun n ↦ nondegProj G n) fun n ↦ by
    simp only [normalizedComplex, ChainComplex.of_d, AlternatingFaceMapComplex.obj_d_eq]
    change nondegProj G (n + 1) ≫ nondegD G n =
      AlternatingFaceMapComplex.objD (replacement G) n ≫ nondegProj G n
    refine eq_of_nondeg hG (nondegIncl_nondegProj_assoc G (n + 1) _) fun m e k ↦ ?_
    obtain rfl : m = n := by omega
    simp only [eqToHom_refl, Category.id_comp]
    have hP : (replacement G).σ k ≫ (PInfty : faceComplex G ⟶ _).f (m + 1) = 0 :=
      σ_comp_PInfty (replacement G) k
    rw [σ_nondegProj_assoc, zero_comp]
    conv_rhs => rw [← PInfty_nondegProj G m, ← Category.assoc
      (AlternatingFaceMapComplex.objD (replacement G) m), ← PInfty_comm_objD, Category.assoc,
      reassoc_of% hP]
    rw [zero_comp]
  retract := by
    ext n : 1
    change (nondegIncl G n ≫ (PInfty : faceComplex G ⟶ _).f n) ≫ nondegProj G n = 𝟙 _
    rw [Category.assoc, PInfty_nondegProj, nondegIncl_nondegProj]

end InfinityCat.FilteredHomology
