/-
The Khovanov homology of diagrams without crossings, and maps between two of them.
-/
import Canon.BarNatan.GradedHomology
import Canon.BarNatan.MovieHomology
import Canon.Lemmas.BarNatan.BirthDeathSign
import Canon.Lemmas.BarNatan.CrossinglessHomology
import Canon.Lemmas.BarNatan.CubeGrading

/-!
# The bigraded homology of diagrams without crossings

For a diagram without crossings that consists of `n` circles, the homology in degree `0` is free
on the sets of circles, the set `S` in degree `n - 2 |S|`.  A chain map between two such diagrams
induces zero on homology only if its matrix under Khovanov's field theory is zero.

## Main results

* `Lasagna.DeathMovie.exists_linearEquiv_part`, `Lasagna.DeathMovie.part_eq_bot`.
* `Lasagna.DeathMovie.khovanovCoeff_eq_zero`.
-/

open BarNatan CategoryTheory

noncomputable section

namespace Lasagna.DeathMovie

attribute [local instance] Abelian.hasFiniteBiproducts

variable {T : OrientedTangleDiagram []}

/-- The loops of the smoothing of a diagram without crossings are its closed curves. -/
def loopEquiv (hT : T.numCrossings = 0) (s : T.State) :
    (T.smoothing s).Loop ≃ Fin T.arcs.loops :=
  haveI hE : IsEmpty T.Crossing := by
    unfold TangleDiagram.Crossing
    rw [hT]
    infer_instance
  haveI : IsEmpty (T.arcs.SubstLoop fun c =>
      (crossingSmoothing (T.oddOver c) (s c)).toArcDiagram) := by
    refine ⟨fun γ => ?_⟩
    obtain ⟨c, -⟩ := γ
    induction c using Quotient.inductionOn with
    | _ z =>
      rcases z with (q | ⟨c, -⟩) | ⟨c, -⟩
      · exact q.elim0
      · exact isEmptyElim c
      · exact isEmptyElim c
  haveI : IsEmpty (Σ c : T.Crossing, (crossingSmoothing (T.oddOver c) (s c)).Loop) :=
    ⟨fun x => isEmptyElim x.1⟩
  Equiv.sumEmpty _ _

/-- The groups of a diagram without crossings vanish outside homological degree `0`. -/
theorem part_eq_bot (hT : T.numCrossings = 0) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) {i : ℤ} (hi : i ≠ 0) (j : ℤ) :
    khovanovHomologyPart T lo so i j = ⊥ := by
  have := ModuleCat.subsingleton_of_isZero (isZero_homology_of_crossingless
    (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) hT lo so i hi)
  exact Subsingleton.elim _ _

/-- In degree `0` the homology of a diagram without crossings is free on the sets of its circles,
graded by the number of circles less twice the size of the set. -/
theorem exists_linearEquiv_part (hT : T.numCrossings = 0) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) :
    ∃ e : (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).obj
        ⟨(toKob 0).obj (khovanovBracket T lo so)⟩ ≃ₗ[ℤ] (Finset (Fin T.arcs.loops) → ℤ),
      ∀ (j : ℤ) (x : (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).obj
          ⟨(toKob 0).obj (khovanovBracket T lo so)⟩),
        x ∈ khovanovHomologyPart T lo so 0 j ↔
          ∀ S, e x S ≠ 0 → (T.arcs.loops : ℤ) - 2 * S.card = j := by
  have hempty : ∀ r : ℤ, r ≠ 0 →
      Limits.IsZero ((tqftComplex ((toKob 0).obj (khovanovBracket T lo so))).X r) := fun r hr =>
    (Mat_.lift _).map_isZero
      (@isZero_of_isEmpty _ _ _ _ (isEmpty_bracket_X_of_crossingless hT lo so r hr))
  obtain ⟨e₁, he₁⟩ := exists_linearEquiv_map_comap_eq_map
    (tqftComplex ((toKob 0).obj (khovanovBracket T lo so))) 0
    ((hempty (0 + 1) (by omega)).eq_of_tgt _ _) ((hempty (0 - 1) (by omega)).eq_of_src _ _)
  have hpos : 0 < (cubeLayer T.Crossing T.numNegative 0).card :=
    Finset.card_pos.2 ⟨crossinglessState hT, (mem_cubeLayer_of_crossingless hT _ 0).2 rfl⟩
  have hle : (cubeLayer T.Crossing T.numNegative 0).card ≤ 1 :=
    Finset.card_le_one.2 fun a _ b _ => state_eq_of_crossingless hT a b
  let hU : Unique (((toKob 0).obj (khovanovBracket T lo so)).obj.X 0).ι :=
    ⟨⟨(⟨0, hpos⟩ : Fin (cubeLayer T.Crossing T.numNegative 0).card)⟩,
      fun a : Fin (cubeLayer T.Crossing T.numNegative 0).card => Fin.ext (by
        have := a.isLt
        show (a : ℕ) = 0
        omega)⟩
  let s₀ : T.State := cubeVertex so T.numNegative 0 ⟨0, hpos⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : (tqftComplex ((toKob 0).obj (khovanovBracket T lo so))).X 0 ≃ₗ[ℤ]
      (khovanovTQFT.obj (Cob3l.of (T.smoothing s₀))).carrier, ∀ q z,
      z ∈ homogeneousChains ((toKob 0).obj (khovanovBracket T lo so)) 0 q ↔
        e z ∈ (khovanovTQFT.obj (Cob3l.of (T.smoothing s₀))).part q := by
    obtain ⟨e, he⟩ := exists_linearEquiv_mem_iInf_comap_π_iff
      fun p : (((toKob 0).obj (khovanovBracket T lo so)).obj.X 0).ι =>
        (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
          ((((toKob 0).obj (khovanovBracket T lo so)).obj.X 0).X p)
    exact ⟨e, fun q z => he (fun p =>
      (khovanovTQFT.obj ((((toKob 0).obj (khovanovBracket T lo so)).obj.X 0).X p)).part q) z⟩
  let eL := loopEquiv hT s₀
  let e₃ : (khovanovTQFT.obj (Cob3l.of (T.smoothing s₀))).carrier ≃ₗ[ℤ]
      (Finset (Fin T.arcs.loops) → ℤ) :=
    LinearEquiv.funCongrLeft ℤ ℤ (Equiv.finsetCongr eL.symm)
  have hp : T.numPositive = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => (Fin.cast hT c).elim0)
  refine ⟨e₁.symm.trans (e₂.trans e₃), fun j x => ?_⟩
  have hj : j - ((0 : ℤ) + T.numPositive - T.numNegative) = j := by
    rw [hp, T.numNegative_eq_zero hT]
    simp
  unfold khovanovHomologyPart
  rw [hj]
  refine (congrArg (x ∈ ·) (he₁ (homogeneousChains _ 0 j))).to_iff.trans ?_
  refine Iff.trans (b := e₁.symm x ∈ homogeneousChains ((toKob 0).obj (khovanovBracket T lo so)) 0 j)
    ⟨?_, fun h => ⟨_, h, e₁.apply_symm_apply x⟩⟩ ?_
  · rintro ⟨z, hz, rfl⟩
    exact (e₁.symm_apply_apply z).symm ▸ hz
  refine (he₂ j _).trans ((show _ ↔ ∀ S : Finset (T.smoothing s₀).Loop,
    e₂ (e₁.symm x) S ≠ 0 → (T.smoothing s₀).stateDegree S = j from Iff.rfl).trans ?_)
  have hdeg : ∀ S : Finset (Fin T.arcs.loops),
      (T.smoothing s₀).stateDegree (Equiv.finsetCongr eL.symm S) =
        (T.arcs.loops : ℤ) - 2 * S.card := fun S => by
    unfold Smoothing.stateDegree
    rw [Fintype.card_congr eL, Fintype.card_fin, Equiv.finsetCongr_apply, Finset.card_map]
  constructor
  · exact fun h S hS => (hdeg S).symm.trans (h _ hS)
  · intro h S hS
    have hS' : Equiv.finsetCongr eL.symm (Equiv.finsetCongr eL S) = S := by
      rw [← Equiv.finsetCongr_symm, Equiv.symm_apply_apply]
    rw [← hS', hdeg]
    exact h _ fun h0 => hS ((congrArg (e₂ (e₁.symm x)) hS').symm.trans h0)

/-- A chain map in degree `0` between complexes whose neighbouring objects vanish is zero if it
induces zero on homology. -/
theorem f_zero_eq_zero {R : Type} [CommRing R] {K L : CochainComplex (ModuleCat.{0} R) ℤ}
    (hK : Limits.IsZero (K.X 1)) (hL : Limits.IsZero (L.X (-1))) (φ : K ⟶ L)
    (h : HomologicalComplex.homologyMap φ 0 = 0) : φ.f 0 = 0 := by
  have : IsIso (K.iCycles 0) :=
    K.isIso_iCycles 0 1 (by simp) (hK.eq_of_tgt _ _)
  have : IsIso (L.homologyπ 0) :=
    L.isIso_homologyπ (-1) 0 (by simp) (hL.eq_of_src _ _)
  have hc : HomologicalComplex.cyclesMap φ 0 = 0 := by
    rw [← cancel_mono (L.homologyπ 0), ← HomologicalComplex.homologyπ_naturality, h,
      Limits.comp_zero, Limits.zero_comp]
  rw [← cancel_epi (K.iCycles 0), ← HomologicalComplex.cyclesMap_i, hc, Limits.zero_comp,
    Limits.comp_zero]

/-- Between two formal complexes with objects in degree `0` alone, read through equalities, a
chain map inducing zero on homology has zero entries under the functor. -/
theorem lift_map_f_zero_eq_zero {K K' L L' : Kom (Mat_ (Cob3l 0))}
    {X Y : CochainComplex (Mat_ (Cob3l 0)) ℤ} (p : K' = K) (q : L = L') (e : K.obj = X)
    (e' : L.obj = Y) (hX : Limits.IsZero (X.X 1)) (hY : Limits.IsZero (Y.X (-1))) {f : X ⟶ Y}
    (h : (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).map
      ((KomH.quotient (Mat_ (Cob3l 0))).map (eqToHom p ≫ (ObjectProperty.homMk
        (eqToHom e ≫ f ≫ eqToHom e'.symm) : K ⟶ L) ≫ eqToHom q)) = 0) :
    (Mat_.lift (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier)).map (f.f 0) = 0 := by
  subst p q e e'
  let G := Mat_.lift (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier)
  refine f_zero_eq_zero (K := (G.mapHomologicalComplex _).obj K'.obj)
    (L := (G.mapHomologicalComplex _).obj L.obj) (G.map_isZero hX) (G.map_isZero hY)
    ((G.mapHomologicalComplex _).map f) ?_
  refine Eq.trans ?_ h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- If the chain map between two diagrams without crossings with the entries `m` induces zero on
homology, the matrix of `m` under Khovanov's field theory is zero. -/
theorem khovanovCoeff_eq_zero {X Y : OrientedTangleDiagram []} (hX : X.numCrossings = 0)
    (hY : Y.numCrossings = 0) (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    {m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
    (h : (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).map
      ((KomH.quotient (Mat_ (Cob3l 0))).map (crossinglessHom hX hY so so' m)) = 0)
    (a : X.State) (a' : Y.State) (S : Finset (X.smoothing a).Loop)
    (S' : Finset (Y.smoothing a').Loop) : Cob3l.khovanovCoeff (m a a') S S' = 0 := by
  have hcard : ∀ {W : OrientedTangleDiagram []}, W.numCrossings = 0 →
      (Fintype.card W.Crossing : ℤ) = 0 := fun hW => by
    rw [Nat.cast_eq_zero, Fintype.card_eq_zero_iff]
    exact ⟨fun c => (Fin.cast hW c).elim0⟩
  unfold crossinglessHom at h
  have h0 := lift_map_f_zero_eq_zero _ _
    (bracket_obj_of_isCommCube X
      ((isCommCube_of_crossingless hX).map_functor (Cob3l.quotient _)) inferInstance so)
    (bracket_obj_of_isCommCube Y
      ((isCommCube_of_crossingless hY).map_functor (Cob3l.quotient _)) inferInstance so')
    (isZero_cubeComplex_X _ _ _ _ _ 1 (Or.inr (by rw [hcard hX, X.numNegative_eq_zero hX]; simp)))
    (isZero_cubeComplex_X _ _ _ _ _ (-1) (Or.inl (by rw [Y.numNegative_eq_zero hY]; simp))) h
  have hpos : ∀ {W : OrientedTangleDiagram []}, W.numCrossings = 0 →
      0 < (cubeLayer W.Crossing W.numNegative 0).card := fun hW =>
    Finset.card_pos.2 ⟨crossinglessState hW, (mem_cubeLayer_of_crossingless hW _ 0).2 rfl⟩
  obtain rfl : a = cubeVertex so X.numNegative 0 ⟨0, hpos hX⟩ := state_eq_of_crossingless hX _ _
  obtain rfl : a' = cubeVertex so' Y.numNegative 0 ⟨0, hpos hY⟩ := state_eq_of_crossingless hY _ _
  let F := khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier
  have h1 : F.map (m (cubeVertex so X.numNegative 0 ⟨0, hpos hX⟩)
      (cubeVertex so' Y.numNegative 0 ⟨0, hpos hY⟩)) = 0 := by
    have h2 := congrArg (fun g => Limits.biproduct.ι (fun i : Fin _ => F.obj
        (Cob3l.of (X.smoothing (cubeVertex so X.numNegative 0 i)))) ⟨0, hpos hX⟩ ≫ g ≫
      Limits.biproduct.π (fun i : Fin _ => F.obj
        (Cob3l.of (Y.smoothing (cubeVertex so' Y.numNegative 0 i)))) ⟨0, hpos hY⟩) h0
    exact ((Limits.biproduct.matrix_components _ _ _).symm.trans h2).trans
      (((congrArg (_ ≫ ·) Limits.zero_comp)).trans Limits.comp_zero)
  exact congrArg (fun g => g.hom (Pi.single S 1) S') h1

end Lasagna.DeathMovie

end
