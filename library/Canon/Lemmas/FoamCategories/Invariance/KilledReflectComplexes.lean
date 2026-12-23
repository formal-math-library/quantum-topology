/-
Reversing the 2-morphisms in the complexes of gl_m without unbounded weights.
-/
import Canon.Lemmas.FoamCategories.Complexes.TwoTerm
import Canon.Lemmas.FoamCategories.Invariance.CommutingComplexes
import Canon.Lemmas.FoamCategories.Invariance.KilledReflect
import Canon.Lemmas.FoamCategories.Invariance.ReflectRickard
import Canon.Lemmas.FoamCategories.Invariance.SlideTwoTerm

/-!
# Reversing the 2-morphisms in bounded complexes

The reflection of `gl_m` without unbounded weights acts on bounded complexes with the degrees
negated.  It keeps homotopy equivalences and composites, sends `T_i 1_λ` to `T_i^{-1} 1_λ`, and
exchanges the two forms of the two-term complex of a half slide.

## Main results

* `FoamCat.killedReflectComplex`, `FoamCat.nonempty_killedReflect_hcompComplex`.
* `FoamCat.nonempty_killedReflect_killedRickard`, `FoamCat.nonempty_killedReflect_slideTwoTerm`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup Limits
  Idempotents Opposite

noncomputable section

namespace FoamCat

/-- The reflected shift of a 1-morphism is the opposite shift. -/
def completedShiftObjIso {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
    (S : Grading.Symmetry B) {a b : B} (f : a ⟶ b) {t s : ℤ} (h : t + s = 0) :
    (S.completed (Shifted.mk a) (Shifted.mk b)).obj (op (Shifted.shiftObj f t)) ≅
      Shifted.shiftObj f s where
  hom := idemMap (t := -t) (t' := s)
    (he := (S.dual_comp _ _).symm.trans (congrArg S.dual (Category.id_comp _)))
    (hd := S.dual_mem (Grading.id_mem f)) (he' := Category.id_comp _) (hd' := Grading.id_mem f)
    (𝟙 f) (Grading.mem_of_eq (by omega) (Grading.id_mem f))
    (by rw [S.dual_id, Category.id_comp, Category.id_comp])
  inv := idemMap (t := s) (t' := -t)
    (he' := (S.dual_comp _ _).symm.trans (congrArg S.dual (Category.id_comp _)))
    (hd' := S.dual_mem (Grading.id_mem f)) (he := Category.id_comp _) (hd := Grading.id_mem f)
    (𝟙 f) (Grading.mem_of_eq (by omega) (Grading.id_mem f))
    (by rw [S.dual_id, Category.id_comp, Category.id_comp])
  hom_inv_id := singleEntry_injective ((singleEntry_comp _ _).trans
    ((Category.id_comp _).trans ((S.dual_id f).symm.trans singleEntry_id.symm)))
  inv_hom_id := singleEntry_injective ((singleEntry_comp _ _).trans
    ((Category.id_comp _).trans singleEntry_id.symm))

variable {k : Type u} [Field k] {n m : ℕ} {lam mu nu : Fin m → ℤ}

/-- The reflection of a bounded complex. -/
def killedReflectComplex
    (K : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu)) :
    BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu) :=
  ⟨negatedComplex (killedReflect n lam mu) K.1, isBounded_negatedComplex _ K.2⟩

/-- Homotopy equivalent complexes have homotopy equivalent reflections. -/
def killedReflectHomotopyEquiv
    {K L : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu)}
    (e : HomotopyEquiv K.1 L.1) :
    HomotopyEquiv (killedReflectComplex K).1 (killedReflectComplex L).1 :=
  negatedHomotopyEquiv (killedReflect n lam mu) e

/-- **The reflection of a composite is the composite of the reflections.** -/
theorem nonempty_killedReflect_hcompComplex
    (K : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu))
    (L : BoundedHomComplex (killedWeight (k := k) n mu) (killedWeight n nu)) :
    Nonempty ((hcompComplex (killedReflectComplex K) (killedReflectComplex L)).1 ≅
      (killedReflectComplex (hcompComplex K L)).1) := by
  have := precomposing_additive (killedWeight (k := k) n lam) (killedWeight n mu)
    (killedWeight n nu)
  have : ∀ f, ((precomposing (killedWeight (k := k) n lam) (killedWeight n mu)
    (killedWeight n nu)).obj f).Additive := precomposing_obj_additive _ _ _
  have := hasMapBifunctor_of_isBounded (precomposing (killedWeight (k := k) n lam)
    (killedWeight n mu) (killedWeight n nu)) K.2 L.2
  have : HomologicalComplex.HasMapBifunctor (negatedComplex (killedReflect n lam mu) K.1)
      (negatedComplex (killedReflect n mu nu) L.1) (precomposing (killedWeight (k := k) n lam)
        (killedWeight n mu) (killedWeight n nu)) (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded _ (killedReflectComplex K).2 (killedReflectComplex L).2
  exact nonempty_negatedCompositeIso (G₁ := killedReflect n lam mu) (G₂ := killedReflect n mu nu)
    (G₃ := killedReflect n lam nu) (fun P Q => (killedReflectCompIso P Q).symm)
    (fun {P P'} η Q => (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (killedReflectCompIso_natural_left η Q)).trans
        (Iso.inv_hom_id_assoc _ _))).symm)
    (fun P {Q Q'} θ => (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (killedReflectCompIso_natural_right P θ)).trans
        (Iso.inv_hom_id_assoc _ _))).symm) K.2

/-- A 1-morphism alone in degree `0` goes to its reflection there. -/
theorem nonempty_killedReflect_single (P : killedWeight (k := k) n lam ⟶ killedWeight n mu) :
    Nonempty ((killedReflectComplex (singleComplex P)).1 ≅
      (singleComplex ((killedReflect n lam mu).obj (op P))).1) := by
  have : HasZeroObject (killedWeight (k := k) n lam ⟶ killedWeight n mu) :=
    hasZeroObject_of_hasFiniteBiproducts _
  exact nonempty_iso_single_of_isZero _ 0
    ((killedReflect n lam mu).mapIso (HomologicalComplex.singleObjXSelf _ 0 P).symm.op)
    fun j hj => (killedReflect n lam mu).map_isZero
      (HomologicalComplex.isZero_single_obj_X _ 0 P (-j) (by omega)).op

/-- The reflection of a word is the word with the opposite shift. -/
theorem nonempty_killedReflect_killedWord (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) {t s : ℤ} (h : t + s = 0) :
    Nonempty ((killedReflect n lam mu).obj (op (killedWord (k := k) n w lam mu hw t)) ≅
      killedWord n w lam mu hw s) :=
  ⟨(toKilled n lam mu).mapIso
    (completedShiftObjIso (glSymmetry k m) (homMk w hw) h)⟩

/-- **The reflection of `T_i 1_λ` is `T_i^{-1} 1_λ`.** -/
theorem nonempty_killedReflect_killedRickard (i : Fin (m - 1)) (h : glReflect i lam = mu) :
    Nonempty ((killedReflectComplex (killedRickard (k := k) n i lam mu h false)).1 ≅
      (killedRickard n i lam mu h true).1) := by
  subst h
  obtain ⟨e⟩ := nonempty_negated_rickardComplex (c := glBubble k m) (glCartan m)
    (fun a b => (ReductiveDatum.gl m).coroot_root a b) i lam (fun a => glQ_self k a)
    (glQ_isWeightedHomogeneous k)
  let F := toKilled (k := k) n lam (glReflect i lam)
  exact ⟨HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
      (fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm) ≪≫
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso e⟩

variable (i j : Fin (m - 1)) (mu mu' : Fin m → ℤ)

/-- The reflection of the crossing of neighbouring strands is the crossing back. -/
theorem exists_killedReflect_killedCross (hji : (glCartan m).cartan j i = -1)
    (hij : (glCartan m).cartan i j = -1)
    (hw : wordAct (act (glRoot m)) [((1 : ℤˣ), j), (1, i)] mu = mu')
    (hw' : wordAct (act (glRoot m)) [((1 : ℤˣ), i), (1, j)] mu = mu') {t t' : ℤ}
    (h : t + t' = 1) :
    ∃ (e₀ : (killedReflect n mu mu').obj
        (op (killedWord (k := k) n [((1 : ℤˣ), i), (1, j)] mu mu'
          (wordAct_swap_pair i j mu mu' hw) (t - 1))) ≅
        killedWord n [((1 : ℤˣ), i), (1, j)] mu mu' hw' t')
      (e₁ : (killedReflect n mu mu').obj
        (op (killedWord (k := k) n [((1 : ℤˣ), j), (1, i)] mu mu' hw t)) ≅
        killedWord n [((1 : ℤˣ), j), (1, i)] mu mu' (wordAct_swap_pair j i mu mu' hw') (t' - 1)),
      e₀.inv ≫ (killedReflect n mu mu').map (killedCross (k := k) n i j mu mu' hji hw t).op ≫
        e₁.hom = killedCross n j i mu mu' hij hw' t' := by
  let i₀ := completedShiftObjIso (glSymmetry k m)
    (homMk _ (wordAct_swap_pair i j mu mu' hw) :
      U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu ⟶
        U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu')
    (t := t - 1) (s := t') (by omega)
  let i₁ := completedShiftObjIso (glSymmetry k m)
    (homMk _ hw :
      U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu ⟶
        U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu')
    (t := t) (s := t' - 1) (by omega)
  refine ⟨(toKilled n mu mu').mapIso i₀, (toKilled n mu mu').mapIso i₁, ?_⟩
  refine ((congrArg (_ ≫ ·) ((toKilled n mu mu').map_comp _ _).symm).trans
    ((toKilled n mu mu').map_comp _ _).symm).trans (congrArg (toKilled n mu mu').map ?_)
  refine singleEntry_injective ((singleEntry_completed_conj (glSymmetry k m) _ i₀.inv i₁.hom).trans
    ?_)
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ((reflect_cell _).trans ?_))
  exact cell_congr (flipU_gen_cross _ _ _ _ _)

/-- **The reflection of the two-term complex of a half slide** is the other one. -/
theorem nonempty_killedReflect_slideTwoTerm (hji : (glCartan m).cartan j i = -1)
    (hij : (glCartan m).cartan i j = -1)
    (hw : wordAct (act (glRoot m)) [((1 : ℤˣ), j), (1, i)] mu = mu')
    (hw' : wordAct (act (glRoot m)) [((1 : ℤˣ), i), (1, j)] mu = mu') {t t' : ℤ}
    (h : t + t' = 1) :
    Nonempty ((killedReflectComplex (slideTwoTerm k n i j mu mu' hji hw t)).1 ≅
      (slideTwoTerm k n j i mu mu' hij hw' t').1) := by
  obtain ⟨e₀, e₁, he⟩ :=
    exists_killedReflect_killedCross (k := k) (n := n) i j mu mu' hji hij hw hw' h
  obtain rfl : t' = 1 - t := by omega
  have hR : (ComplexShape.up ℤ).Rel (-t) (1 - t) := by simp; ring
  have hR' : (ComplexShape.up ℤ).Rel (-(1 - t)) (1 - (1 - t)) := by simp
  have hne : (-t : ℤ) ≠ 1 - t := by omega
  have hX₀ : -(-(1 - t)) = 1 - t := neg_neg _
  have hX₁ : -(1 - (1 - t)) = -t := by omega
  let K := HomologicalComplex.double (killedCross (k := k) n i j mu mu' hji hw t) hR
  let G := killedReflect (k := k) n mu mu'
  let φ₀ : (killedReflectComplex (slideTwoTerm k n i j mu mu' hji hw t)).1.X (-(1 - t)) ≅ _ :=
    G.mapIso ((HomologicalComplex.XIsoOfEq K hX₀) ≪≫
      HomologicalComplex.doubleXIso₁ _ hR hne).symm.op ≪≫ e₀
  let φ₁ : (killedReflectComplex (slideTwoTerm k n i j mu mu' hji hw t)).1.X (1 - (1 - t)) ≅ _ :=
    G.mapIso ((HomologicalComplex.XIsoOfEq K hX₁) ≪≫
      HomologicalComplex.doubleXIso₀ _ hR).symm.op ≪≫ e₁
  refine nonempty_iso_double_of_isZero _ hR' _ φ₀ φ₁ ?_ fun q h₀ h₁ => G.map_isZero
    (HomologicalComplex.isZero_double_X _ hR (-q) (by omega) (by omega)).op
  refine (Iso.eq_comp_inv _).2 ?_
  rw [Category.assoc, ← he]
  show (e₀.inv ≫ G.map _) ≫ G.map (K.d (-(1 - (1 - t))) (-(-(1 - t)))).op ≫ G.map _ ≫ e₁.hom = _
  rw [Category.assoc, ← G.map_comp_assoc, ← G.map_comp_assoc]
  refine congrArg (fun x => e₀.inv ≫ G.map x ≫ e₁.hom) (Quiver.Hom.unop_inj ?_)
  simp [K, HomologicalComplex.double_d _ hR hne]

end FoamCat

end
