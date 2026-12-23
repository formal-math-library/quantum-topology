/-
Non-vanishing of the plus homology of a part passes to a diagram of a manifold.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.TwistedDiagram
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Proofs.Relation
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticAdmissible
import Canon.Lemmas.FloerAnalysis.Flavours.PlusChain
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusPersistence
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinStabilisation
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.SpinGeneratorsClosed

/-!
# The part of a generator on a diagram of a manifold

A pointed diagram that a pointed diffeomorphism carries to the pointed diagram of a diagram of a
manifold has, as the part of a generator, the generators over one `Spin^c` structure.  If the plus
homology of the part is not zero at a path of every generic set, neither is that of the structure.

## Main results

* `FloerTheory.TorsionNonvanishing.isAdmissibleFor_plus`: an admissible pointed diagram is admitted
  for every structure.
* `FloerTheory.TorsionNonvanishing.exists_isImageSet`: every set has a preimage set.
* `FloerTheory.TorsionNonvanishing.isImageSet_part`: the part is that of a structure.
* `FloerTheory.TorsionNonvanishing.holdsForGenericPath_ne_zero_of_part`: the non-vanishing.
-/

open scoped Manifold ContDiff Polynomial
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.FlavourLevels
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {P P' : PointedDiagram}

/-- Every set of generators of the target of a pointed diffeomorphism has a preimage set. -/
theorem exists_isImageSet (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P'.Surface)
    (S' : Set P'.Generator) : ∃ S : Set P.Generator, IsImageSet e S S' := by
  refine ⟨{x | ∃ (h : P'.d = P.d) (q : Fin P.d → P.Surface), ∃ y ∈ S',
    x.1 = SymmetricProductSpace.mk q ∧
      y.1 = SymmetricProductSpace.mk fun i => e (q (Fin.cast h i))}, fun h x y q hx hy => ?_⟩
  refine ⟨?_, fun hy' => ⟨h, q, y, hy', hx, hy⟩⟩
  rintro ⟨h', q', y', hy', hx', hq'⟩
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q' q).1 (hx'.symm.trans hx)
  convert hy' using 1
  refine Subtype.ext (hy.trans ((SymmetricProductSpace.mk_eq_mk_iff _ _).2
    ⟨((finCongr h).trans π.symm).trans (finCongr h).symm, funext fun i => ?_⟩ |>.trans hq'.symm))
  simp [hπ]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {hd : 0 < E.genus + 1 - 1}

/-- **An admissible pointed diagram is admitted by `+`** for every structure. -/
theorem isAdmissibleFor_plus (h : (pointed E hd).IsAdmissible)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) : E.IsAdmissibleFor .plus s := by
  have hE : E.IsAdmissible := by
    have := (PointedDiagram.isAdmissible_ofComplex_iff E.isDiagram hd (fun _ _ => ⟨rfl, rfl⟩)
      fun _ => rfl).1 h
    rwa [range_const] at this
  exact ⟨fun hl => absurd hl (show ¬ (0 : ℤ) ≤ -1 by norm_num),
    fun _ => AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hE s⟩

/-- **The part of a generator lies over the generators of a structure.** -/
theorem isImageSet_part (hk : P.k = 1)
    (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (pointed E hd).Surface)
    (he : P.IsPointedDiffeomorphism (pointed E hd) e) {x : P.Generator} {y : E.Generator}
    {q : Fin P.d → P.Surface} {h : (pointed E hd).d = P.d}
    (hx : x.1 = SymmetricProductSpace.mk q)
    (hy : y.1 = SymmetricProductSpace.mk fun i => e (q (Fin.cast h i)))
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hs : y ∈ E.spinGenerators s) :
    IsImageSet e (part P x) (E.spinGenerators s) := by
  have hcl : IsClassClosed P (part P x) := fun a b c =>
    ⟨fun ha => part_closed hk x a b ha c, fun hb => by
      obtain ⟨φ⟩ := c
      obtain ⟨ψ, -⟩ := exists_inverse_class P.isCurveFamily_lower P.isCurveFamily_upper P.crosses
        a.2 b.2 φ
      exact part_closed hk x b a hb ⟨ψ⟩⟩
  obtain ⟨S, hS⟩ := exists_isImageSet e (E.spinGenerators s : Set (pointed E hd).Generator)
  have hSc := (isClassClosed_spinGenerators hd s).of_isImageSet he hS
  have hxS : x ∈ S := (hS h x y q hx hy).2 hs
  obtain ⟨T, hT⟩ := exists_isImageSet e.symm (part P x)
  have hTc := hcl.of_isImageSet (MOV.isPointedDiffeomorphism_symm he) hT
  have hT' : ∀ (hh : (pointed E hd).d = P.d) (a : P.Generator) (b : (pointed E hd).Generator)
      (r : Fin P.d → P.Surface), a.1 = SymmetricProductSpace.mk r →
        b.1 = SymmetricProductSpace.mk (fun i => e (r (Fin.cast hh i))) →
          (b ∈ T ↔ a ∈ part P x) := fun hh a b r ha hb =>
    hT hh.symm b a _ hb (ha.trans (congrArg SymmetricProductSpace.mk (funext fun i => by simp)))
  have hyT : (y : (pointed E hd).Generator) ∈ T :=
    (hT' h x y q hx hy).2 ((mem_part_iff hk).2
      ⟨(WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)⟩)
  intro hh a b r ha hb
  constructor
  · intro ha'
    obtain ⟨φ⟩ := (mem_part_iff hk).1 ha'
    exact (hS hh a b r ha hb).1 ((hSc x a ⟨φ⟩).1 hxS)
  · intro hb'
    obtain ⟨φ⟩ := SpinClass.joined_of_mem_spinGenerators E hs hb'
    exact (hT' hh a b r ha hb).1 ((hTc y b ⟨φ⟩).1 hyT)

/-- **Non-zero plus homology of the part gives that of the structure.** -/
theorem holdsForGenericPath_ne_zero_of_part (hk : P.k = 1) (hP : P.IsAdmissible)
    (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (pointed E hd).Surface)
    (he : P.IsPointedDiffeomorphism (pointed E hd) e) {x : P.Generator} {y : E.Generator}
    {q : Fin P.d → P.Surface} {h : (pointed E hd).d = P.d}
    (hx : x.1 = SymmetricProductSpace.mk q)
    (hy : y.1 = SymmetricProductSpace.mk fun i => e (q (Fin.cast h i)))
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hs : y ∈ E.spinGenerators s)
    (A : AnalyticData P) (m : Fin P.k)
    (hne : ∀ Q, A.HoldsForGenericPath Q → ∃ J, Q J ∧
      Nontrivial (floerHomology (range ∘ P.lower) (range ∘ P.upper) (P.w m) J Flavour.plus
        (part P x))) :
    E.HoldsForGenericPath fun J : E.StructurePath =>
      ∃ g : E.homology J .plus (E.spinGenerators s), g ≠ 0 := by
  have hequiv := arePlusEquivalentOn_of_isPointedDiffeomorphism hasPlusPersistence hk hP e he
    ((isClassClosed_spinGenerators hd s).of_isImageSet he (isImageSet_part hk e he hx hy hs))
    (isClassClosed_spinGenerators hd s) (isImageSet_part hk e he hx hy hs)
  have hsq := hasSquareZeroOn_of_isAdmissible MinusParity.systemInputs hk hP
    ((isClassClosed_spinGenerators hd s).of_isImageSet he (isImageSet_part hk e he hx hy hs))
  have hE : (pointed E hd).IsAdmissible := by
    obtain ⟨τ, -, hl, hu, hw⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one e he
      (show (Beltrami.Deformation.ofDiffeomorph e he.1).weight 1 = 1 from Real.smoothTransition.one)
    exact Transport.isAdmissible_map hl hu hw
      ((Beltrami.Deformation.ofDiffeomorph e he.1).isAdmissible_diagramAt hP 1)
  obtain ⟨Q, Q', hQ, hQ', hQQ⟩ := hequiv.exists_homology_equiv hsq
    (hasSquareZeroOn_of_isAdmissible MinusParity.systemInputs rfl hE
      (isClassClosed_spinGenerators hd s)) (f := Flavour.plus) (by simp [Flavour.plus])
    A (data E hd)
  obtain ⟨J₀, hJ₀, hne₀⟩ := hne Q hQ
  refine AnalyticDiagram.holdsForGenericPath_mono
    (AnalyticBridge.holdsForGenericPath_of_data E hd hQ') fun J hJ => ?_
  obtain ⟨φ⟩ := hQQ J₀ J hJ₀ hJ m (0 : Fin 1)
  have : Nontrivial (E.homology J .plus (E.spinGenerators s)) := φ.symm.toEquiv.nontrivial
  exact exists_ne 0

end FloerTheory.TorsionNonvanishing

end
