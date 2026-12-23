import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.LanglandsTheory.ColourChains.GlobalMorphisms
import Canon.Lemmas.LanglandsStatement.ChainPointFixtures

/-!
# Chains of one bundle on the projective line

On the projective line over a field the points with coordinates in the field are different.  At
two of them the chains of a bundle have no morphism.  Over `k × k` exchanging the factors is an
endomorphism of the chain at a constant point other than the identity, with square the identity.

## Main results

* `LanglandsTheory.ColourChains.linePoint_injective`: rational points of the projective line.
* `LanglandsTheory.ColourChains.isEmpty_hom_lineChain`: no morphism at different points.
* `LanglandsTheory.ColourChains.exists_swap_involution`: a morphism and a composite computed.
-/

noncomputable section

universe u w

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands LanglandsStatement

namespace LanglandsTheory.ColourChains

variable {k : Type u} [Field k]

instance : Subsingleton (CommAlgCat.of k k ⟶ CommAlgCat.of k k) :=
  ⟨fun _ _ => CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _)⟩

/-- The point of the projective line with a coordinate in the field, on the first chart. -/
def linePoint (a : k) : testScheme (CommAlgCat.of k k) ⟶ projectiveLine k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id k) fun _ : Fin 1 => a))
      ≫ projectiveLine.chart k 0) <| by
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (projectiveLine.chart_hom k 0)).trans ((Spec.map_comp _ _).symm.trans ?_))
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r =>
      MvPolynomial.eval₂_C (RingHom.id k) (fun _ : Fin 1 => a) r))

/-- Different coordinates give different points. -/
theorem linePoint_injective : Function.Injective (linePoint (k := k)) := fun a b h => by
  have e := Spec.map_injective
    ((cancel_mono (projectiveLine.chart k 0)).1 (congrArg (fun f => f.left) h))
  exact (MvPolynomial.eval₂Hom_X' (RingHom.id k) (fun _ : Fin 1 => a) 0).symm.trans
    ((congrArg (fun φ => φ.hom (MvPolynomial.X (0 : Fin 1))) e).trans
      (MvPolynomial.eval₂Hom_X' (RingHom.id k) (fun _ : Fin 1 => b) 0))

/-- The trivial bundle on the projective line over an algebra. -/
abbrev lineBundle (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] (R : CommAlgCat.{u} k) :
    SchemeTorsor G (projectiveLine k ⊗ testScheme R) :=
  SchemeTorsor.trivial G _

variable (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- The chain of the trivial bundle with one step at a point of the projective line. -/
abbrev lineChain {R : CommAlgCat.{u} k} (p : testScheme R ⟶ projectiveLine k) :
    GlobalChain.{u, w} (projectiveLine k) G :=
  constantChain heckeStep (fun _ => p) (lineBundle G R)

/-- At different rational points there is no morphism. -/
theorem isEmpty_hom_lineChain {a b : k} (h : a ≠ b) :
    IsEmpty (lineChain.{u, w} G (linePoint a) ⟶ lineChain G (linePoint b)) := by
  have : Subsingleton ((lineChain.{u, w} G (linePoint a)).algebra ⟶
      (lineChain.{u, w} G (linePoint b)).algebra) :=
    inferInstanceAs (Subsingleton (CommAlgCat.of k k ⟶ CommAlgCat.of k k))
  refine isEmpty_hom rfl (𝟙 (CommAlgCat.of k k)) (0 : Fin 1) (0 : Fin 1) fun e => h ?_
  refine linePoint_injective (Eq.symm ?_)
  exact (e : linePoint b = testHom (𝟙 (CommAlgCat.of k k)) ≫ linePoint a).trans
    ((congrArg (· ≫ linePoint a) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _))

/-- The exchange of the factors of `k × k`. -/
def swapAlg : CommAlgCat.of k (k × k) ⟶ CommAlgCat.of k (k × k) :=
  CommAlgCat.ofHom ((AlgHom.snd k k k).prod (AlgHom.fst k k k))

/-- It is not the identity. -/
theorem swapAlg_ne_id : (swapAlg : CommAlgCat.of k (k × k) ⟶ _) ≠ 𝟙 _ := fun h =>
  zero_ne_one (α := k) (congrArg Prod.fst (congrArg (fun φ => φ.hom ((1 : k), (0 : k))) h))

/-- The point with a coordinate in the field, over `k × k`. -/
def constantPoint (a : k) : testScheme (CommAlgCat.of k (k × k)) ⟶ projectiveLine k :=
  testHom (CommAlgCat.ofHom (Algebra.ofId k (k × k))) ≫ linePoint a

/-- Exchanging the factors fixes it. -/
theorem swapAlg_constantPoint (a : k) :
    testHom swapAlg ≫ constantPoint a = constantPoint a := by
  rw [constantPoint, ← Category.assoc, ← PuncturedDiscData.testHom_comp]
  exact congrArg (fun φ => testHom φ ≫ linePoint a)
    (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k × k) _ _))

/-- Exchanging the factors is an endomorphism of the chain at a constant point other than the
identity, and composed with itself it is the identity. -/
theorem exists_swap_involution (a : k) :
    ∃ s : lineChain.{u, w} G (constantPoint a) ⟶ lineChain G (constantPoint a),
      GlobalChain.Hom.map s = swapAlg ∧ s ≠ 𝟙 _ ∧ s ≫ s = 𝟙 _ := by
  let R : CommAlgCat.{u} k := CommAlgCat.of k (k × k)
  let A := lineChain.{u, w} G (constantPoint a)
  let P := lineBundle G R
  let f := projectiveLine k ◁ testHom (swapAlg (k := k))
  let e : SchemeTorsor.MapOver f P P := ChainPoint.Sanity.trivialMap f
  have hs : (swapAlg : R ⟶ R) ≫ swapAlg = 𝟙 R :=
    CommAlgCat.hom_ext (AlgHom.ext fun x => rfl)
  have hf : f ≫ f = 𝟙 _ := by
    refine ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans ?_)
    refine (congrArg (_ ◁ ·) ((PuncturedDiscData.testHom_comp _ _).symm.trans
      ((congrArg testHom hs).trans (PuncturedDiscData.testHom_id _)))).trans ?_
    exact MonoidalCategory.whiskerLeft_id _ _
  have hd : e.hom ≫ e.hom = 𝟙 _ := (ChainPoint.Sanity.trivialMap_comp (G := G) hf).trans
    (ChainPoint.Sanity.trivialMap_self (G := G) rfl)
  obtain ⟨s, h₁, h₂⟩ := exists_constant_involution (ρ := heckeStep.{w})
    (x := fun _ => constantPoint a) P swapAlg (fun _ => (swapAlg_constantPoint a).symm) e hs hd
  exact ⟨s, h₁, fun h => swapAlg_ne_id (h₁.symm.trans (congrArg GlobalChain.Hom.map h)), h₂⟩

end LanglandsTheory.ColourChains

end
