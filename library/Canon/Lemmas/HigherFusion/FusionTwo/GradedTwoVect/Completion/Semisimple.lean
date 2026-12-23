/-
Graded 2-vector spaces are the semisimple completion of the linearised group.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Completion.Homomorphism
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Fusion
import Canon.Lemmas.HigherFusion.FusionTwo.SemisimpleCompletion

/-!
# Graded 2-vector spaces as a semisimple completion

Every graded 2-vector space is a sum of lines and every 1-morphism between lines is a sum of
identities.  So the functor of lines is the semisimple completion of the linearised set of degrees,
and for a normalised 4-cocycle `ω` of a finite group it is a monoidal homomorphism from the twisted
linearised group to the twisted graded 2-vector spaces.

## Main results

* `HigherFusion.GradedTwoVect.isSemisimpleCompletion_line`: the functor of lines is a semisimple
  completion.
* `HigherFusion.GradedTwoVect.exists_homomorphism_isSemisimpleCompletion`: the monoidal form.
-/

universe u v

open CategoryTheory Bicategory CategoryTheory.Linearisation
open scoped Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v}

instance locallyLinear_line : (line (k := k) (G := G)).LocallyLinear k where
  map₂_add _ _ := hom₂_ext fun x y => (lineCell_mat _ _ x y).trans
    (congrArg₂ (· + ·) (lineCell_mat _ _ x y) (lineCell_mat _ _ x y)).symm
  map₂_smul r _ := hom₂_ext fun x y => (lineCell_mat _ _ x y).trans
    (congrArg (r * ·) (lineCell_mat _ _ x y)).symm

theorem bijective_line_map₂ {a b : Linearisation k (Discrete G)} (f g : a ⟶ b) :
    Function.Bijective (line.map₂ : (f ⟶ g) → (line.map f ⟶ line.map g)) := by
  refine ⟨fun η θ h => hom_ext ?_, fun η => ⟨⟨η.mat () (), Or.inr (Subsingleton.elim _ _)⟩, ?_⟩⟩
  · exact (lineCell_mat _ _ () ()).symm.trans ((congrArg (fun t => t.mat () ()) h).trans
      (lineCell_mat _ _ () ()))
  · exact hom₂_ext fun x y => lineCell_mat _ _ x y

theorem exists_retract_line {a b : Linearisation k (Discrete G)} (f : line.obj a ⟶ line.obj b) :
    ∃ (n : ℕ) (g : Fin n → (a ⟶ b)) (s : ∀ i, f ⟶ line.map (g i)) (r : ∀ i, line.map (g i) ⟶ f),
      ∑ i, s i ≫ r i = 𝟙 f := by
  let e := (Fintype.equivFin (Hom.basis f)).symm
  refine ⟨_, fun i => ⟨Discrete.eqToHom (Hom.deg_tgt f (e i)).symm⟩, fun i => vectorπ f (e i),
    fun i => vectorι f (e i), ?_⟩
  exact (e.sum_comp fun b => vectorπ f b ≫ vectorι f b).trans (sum_vectorπ_ι f)

theorem exists_condensate_line (X : GradedTwoVect k G) :
    ∃ (n : ℕ) (a : Fin n → Linearisation k (Discrete G)) (f : ∀ i, X ⟶ line.obj (a i))
      (g : ∀ i, line.obj (a i) ⟶ X) (s : ∀ i, 𝟙 X ⟶ f i ≫ g i) (r : ∀ i, f i ≫ g i ⟶ 𝟙 X),
      ∑ i, s i ≫ r i = 𝟙 (𝟙 X) := by
  let e := (Fintype.equivFin X.ι).symm
  let f (x : X.ι) : X ⟶ lineObj (X.deg x) := ⟨Unit, fun _ => x, id, fun _ => rfl⟩
  let g (x : X.ι) : lineObj (X.deg x) ⟶ X := ⟨Unit, id, fun _ => x, fun _ => rfl⟩
  let m (x : X.ι) : single (place (𝟙 X) x) ≅ f x ≫ g x :=
    monoIso ⟨fun _ => Meet.mk () () rfl, fun _ => (), fun _ => rfl, fun _ => rfl⟩ (fun _ => 1)
      (fun _ => rfl) fun _ => rfl
  refine ⟨_, fun i => ⟨⟨X.deg (e i)⟩⟩, fun i => f (e i), fun i => g (e i),
    fun i => vectorπ (𝟙 X) (e i) ≫ (m (e i)).hom, fun i => (m (e i)).inv ≫ vectorι (𝟙 X) (e i), ?_⟩
  have h (x : X.ι) : (vectorπ (𝟙 X) x ≫ (m x).hom) ≫ (m x).inv ≫ vectorι (𝟙 X) x =
      vectorπ (𝟙 X) x ≫ vectorι (𝟙 X) x :=
    (Category.assoc _ _ _).trans (congrArg (vectorπ (𝟙 X) x ≫ ·) (Iso.hom_inv_id_assoc _ _))
  exact (Finset.sum_congr rfl fun i _ => h (e i)).trans
    ((e.sum_comp fun b => vectorπ (𝟙 X) b ≫ vectorι (𝟙 X) b).trans (sum_vectorπ_ι (𝟙 X)))

variable [IsAlgClosed k] [Finite G]

/-- **Graded 2-vector spaces are the semisimple completion of the linearised set of degrees.** -/
theorem isSemisimpleCompletion_line : IsSemisimpleCompletion k (line (k := k) (G := G)) where
  isFiniteSemisimpleTwoCategory := isFiniteSemisimpleTwoCategory k G
  locallyLinear := locallyLinear_line
  bijective_map₂ := bijective_line_map₂
  exists_retract := exists_retract_line
  exists_condensate := exists_condensate_line

/-- **The twisted graded 2-vector spaces are the semisimple completion of the twisted linearised
group**, as a monoidal 2-category. -/
theorem exists_homomorphism_isSemisimpleCompletion [Group G] {ω : (Fin 4 → G) → kˣ}
    (hω : IsNormalizedCocycle ω) :
    ∃ K : MonoidalHomomorphism (twistedGroup ω hω) (monoidal ω hω),
      IsSemisimpleCompletion k K.toPseudofunctor :=
  ⟨lineHomomorphism hω, isSemisimpleCompletion_line⟩

end HigherFusion.GradedTwoVect
