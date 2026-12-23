import Canon.Lemmas.LanglandsStatement.GlobalChain.HeckeChains
import Canon.Lemmas.MainEquivalence.Uniformisation.TorsorPoints
import Canon.Lemmas.FurtherNotions.TorsorModification

/-!
# Modifications of torus bundles on a curve

On a smooth projective curve over an algebraically closed field a modification at a point can turn
the trivial bundle of a split torus into one without sections.

## Main results

* `LanglandsStatement.CurveModification.exists_bundle`: a bundle with a section off a point only.
* `LanglandsStatement.CurveModification.exists_chain`: the chain of the modification.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsStatement.HeckeChains LanglandsStatement.TowerChains
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace LanglandsStatement.CurveModification

section Sections

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B} {f : Y' ⟶ Y}
  {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Y} (e : MapOver f Q P)
include e

/-- A section of a torsor gives one of every torsor that restricts it. -/
theorem exists_section {s : Y ⟶ P.tot} (hs : s ≫ P.proj = 𝟙 Y) : ∃ t, t ≫ Q.proj = 𝟙 Y' :=
  ⟨e.isPullback.lift (f ≫ s) (𝟙 Y') (by rw [Category.assoc, hs, Category.comp_id,
    Category.id_comp]), e.isPullback.lift_snd _ _ _⟩

/-- A section of the restriction to everything gives one of the torsor. -/
theorem exists_section_of_isIso [IsIso f] {t : Y' ⟶ Q.tot} (ht : t ≫ Q.proj = 𝟙 Y') :
    ∃ s, s ≫ P.proj = 𝟙 Y :=
  ⟨inv f ≫ t ≫ e.hom, by rw [Category.assoc, Category.assoc, e.isPullback.w, reassoc_of% ht,
    IsIso.inv_hom_id]⟩

end Sections

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The curve over the field is the curve. -/
theorem isIso_fst : IsIso (fst X (testScheme (CommAlgCat.of k k))) := by
  have : IsIso (testScheme (CommAlgCat.of k k)).hom :=
    inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))
  have : IsIso ((Over.forget _).map (fst X (testScheme (CommAlgCat.of k k)))) :=
    inferInstanceAs (IsIso (Limits.pullback.fst X.hom (testScheme (CommAlgCat.of k k)).hom))
  exact isIso_of_reflects_iso _ (Over.forget _)

/-- Rational points are closed. -/
theorem isClosed_range [IsSeparated X.hom] (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    IsClosed (Set.range x.left) := by
  have : IsClosedImmersion (x.left ≫ X.hom) := by
    rw [Over.w]
    exact inferInstanceAs (IsClosedImmersion (Spec.map (𝟙 (CommRingCat.of k))))
  have := IsClosedImmersion.of_comp x.left X.hom
  exact x.left.isClosedEmbedding.isClosed_range

variable [IsAlgClosed k] (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [Nontrivial M] [IsSmoothProjectiveCurve X.hom]

/-- A torus bundle with a section off some points and none on the curve. -/
theorem exists_bundle {J : Type u} [Fintype J] (x : J → (testScheme (CommAlgCat.of k k) ⟶ X))
    (i : J) :
    ∃ P : SchemeTorsor (SplitTorus.scheme k M) (X ⊗ testScheme (CommAlgCat.of k k)),
      (∃ s : graphsComplement x ⟶ P.tot, s ≫ P.proj = graphsComplementι x) ∧
        ∀ s, s ≫ P.proj ≠ 𝟙 _ := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨D, hD⟩ := Module.Projective.exists_dual_ne_zero ℤ hm
  let T := testScheme (CommAlgCat.of k k)
  have := isIso_fst (X := X)
  have : IsIso (fst X T).left := inferInstanceAs (IsIso ((Over.forget _).map (fst X T)))
  have : Subsingleton T.left := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨t⟩ : Nonempty T.left := inferInstanceAs (Nonempty (PrimeSpectrum k))
  have hr : Set.range (x i).left = {(x i).left t} := Set.ext fun y =>
    ⟨fun ⟨s, hs⟩ => hs ▸ congrArg _ (Subsingleton.elim s t), fun h => ⟨t, h.symm⟩⟩
  have hx : IsClosed ({(x i).left t} : Set X.left) := hr ▸ isClosed_range (x i)
  obtain ⟨P, h₁, h₂, -⟩ := FurtherNotions.TorsorModification.exists_torsors M hx
    (U := ⟨_, hx.isOpen_compl⟩) fun y => Iff.rfl
  obtain ⟨s, hs⟩ := h₁ D.toAddMonoidHom
  refine ⟨(P D.toAddMonoidHom).pullback (fst X T), ?_, fun s' hs' => hD ?_⟩
  · obtain ⟨q, hq, -⟩ := openOver_lift (W := X) ⟨_, hx.isOpen_compl⟩ (graphsComplementι x ≫ fst X T)
      (by
        rintro _ ⟨y, rfl⟩ h
        refine (mem_graphsComplementOpens x y.1).1 y.2 i ⟨t, (fst X T).left.homeomorph.injective ?_⟩
        refine Eq.trans ?_ (Set.mem_singleton_iff.1 h).symm
        change Limits.pullback.fst X.hom T.hom (Limits.pullback.lift (x i).left (𝟙 _) _ t) = _
        rw [← Scheme.Hom.comp_apply, Limits.pullback.lift_fst])
    exact ⟨((P _).isPullback_pullbackFst (fst X T)).lift (q ≫ s) (graphsComplementι x)
      (by rw [Category.assoc, hs, hq]), IsPullback.lift_snd _ _ _ _⟩
  · obtain ⟨r, hr⟩ := exists_section_of_isIso (MapOver.ofPullback (P _) (fst X T)) hs'
    exact DFunLike.congr_fun (h₂ _ ⟨r, hr⟩) m

/-- **A modification changes the bundle:** at every point of the curve one colour acts on the
trivial bundle with a result that has no section. -/
theorem exists_chain {ρ : ModuleOperation.{w}} {a : Fin ρ.src.points.index.card}
    (ha : ModuleOperation.actingInputs ρ = {a}) (hr : ∀ j, ModuleOperation.Reaches ρ a j)
    (x : Fin ρ.tgt.size → (testScheme (CommAlgCat.of k k) ⟶ X)) (i : Fin ρ.tgt.size) :
    ∃ (A : GlobalChain.{u, w} X (SplitTorus.scheme k M)) (n n' : GlobalNode A.operation),
      A.operation = ρ ∧ HEq A.points x ∧ n.punctured = ∅ ∧ n'.punctured = ∅ ∧
        (∃ s, s ≫ (A.torsor n).proj = 𝟙 _) ∧ ∀ s, s ≫ (A.torsor n').proj ≠ 𝟙 _ := by
  obtain ⟨P, ⟨s, hs⟩, hP⟩ := exists_bundle M (fun i : ULift.{u} (Fin ρ.tgt.size) => x i.down) ⟨i⟩
  let Q := SchemeTorsor.trivial (SplitTorus.scheme k M) (X ⊗ testScheme (CommAlgCat.of k k))
  obtain ⟨t, ht⟩ : ∃ t, t ≫ Q.proj = 𝟙 _ := ⟨lift (𝟙 _) (toUnit _ ≫ MonObj.one), lift_fst _ _⟩
  let j := graphsComplementι fun i : ULift.{u} (Fin ρ.tgt.size) => x i.down
  let β := SatakeTheory.HeckeKernel.commonIso (Q.ofPoint (j ≫ t) (by rw [Category.assoc, ht,
    Category.comp_id])) (P.ofPoint s hs) (Category.id_comp _) (Category.id_comp _)
  let E := frame (isSteps ha) (hasLabels hr) (⟨CommAlgCat.of k k, x, fun | 0 => Q | 1 => P,
    fun | 0 => β⟩ : OneStep X (SplitTorus.scheme k M) ρ.tgt.size)
  have := GlobalNode.isIso_ι x (n := (isSteps ha).cut 1) rfl
  refine ⟨chain E, (isSteps ha).cut 0, (isSteps ha).cut 1, rfl, HEq.rfl, rfl, rfl,
    exists_section ((E _).bundle 0 le_rfl) ht, fun r hr => ?_⟩
  obtain ⟨r', hr'⟩ := exists_section_of_isIso ((E _).bundle 1 le_rfl) hr
  exact hP r' hr'

end LanglandsStatement.CurveModification

end
