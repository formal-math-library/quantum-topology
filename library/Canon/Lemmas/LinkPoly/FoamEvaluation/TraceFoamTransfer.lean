/-
Foams that carry the colourings of one web to those of another.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.UnimodularRelation

/-!
# Foams that carry colourings

A foam without decorations whose colourings match those of its two ends one to one, all bichrome
surfaces having Euler characteristic zero, has degree zero and a colour matrix with one entry in
each row.  If one such foam leads back, the two foams match the colourings, so dual families and
integral splittings pass from one web to the other.

* `GlFoam.CarriesColourings`: the condition on a foam.
* `GlFoam.CarriesColourings.exists_matchesColourings`: two such foams match the colourings.
* `GlFoam.CarriesColourings.hasDualFamilies_iff`,
  `GlFoam.CarriesColourings.hasIntegralSplitting_iff`: the transfer.
-/

namespace GlFoam

open FoamBetween

variable {N : ℕ} {Γ Γ' : PlaneWeb}

/-- The colourings of the foam go from each colouring of the bottom web, in one way, to its image
under `φ`; the decorations are one and the bichrome surfaces have Euler characteristic zero. -/
structure CarriesColourings (W : FoamBetween Γ Γ')
    (φ : (Fin Γ.numEdges → Finset (Fin N)) → Fin Γ'.numEdges → Finset (Fin N)) : Prop where
  /-- At the top lies the image of the bottom. -/
  top_eq : ∀ c, W.topPigments c = φ (W.bottomPigments c)
  /-- The bottom fixes the colouring. -/
  eq_of_bottom : ∀ c c' : Colouring N W.toFoam,
    W.bottomPigments c = W.bottomPigments c' → c = c'
  /-- Every colouring lies at the bottom of one of the foam. -/
  exists_bottom : ∀ γ, Γ.IsColouring (N := N) γ →
    ∃ c : Colouring N W.toFoam, W.bottomPigments c = γ
  /-- The bichrome surfaces have Euler characteristic zero. -/
  eulerChar_eq_zero : ∀ (c : Colouring N W.toFoam) (i j : Fin N),
    eulerChar W.vertex (c.bichrome i j) = 0
  /-- The decorations are one. -/
  decoration_eq_one : ∀ f, W.decoration f = 1

variable {W : FoamBetween Γ Γ'} {W' : FoamBetween Γ' Γ}
  {φ : (Fin Γ.numEdges → Finset (Fin N)) → Fin Γ'.numEdges → Finset (Fin N)}
  {ψ : (Fin Γ'.numEdges → Finset (Fin N)) → Fin Γ.numEdges → Finset (Fin N)}

namespace CarriesColourings

/-- The image of a colouring is a colouring. -/
theorem isColouring (hW : CarriesColourings W φ) {γ : Fin Γ.numEdges → Finset (Fin N)}
    (hγ : Γ.IsColouring γ) : Γ'.IsColouring (φ γ) := by
  obtain ⟨c, rfl⟩ := hW.exists_bottom γ hγ
  rw [← hW.top_eq]
  exact W.isColouring_topPigments c

/-- The image of a fillable colouring is fillable, if it leads back to a fillable one. -/
theorem isFillable (hW : CarriesColourings W φ) (hW' : CarriesColourings W' ψ)
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : IsFillable γ)
    (hψ : ψ (φ γ) = γ) : IsFillable (φ γ) := by
  obtain ⟨c, rfl⟩ := hW.exists_bottom γ hγ.isColouring
  obtain ⟨c', hc'⟩ := hW'.exists_bottom _ (W.isColouring_topPigments c)
  rw [← hW.top_eq]
  refine IsFillable.of_foams W W' c c' hc'.symm hγ ?_
  rw [hW'.top_eq, hc', hW.top_eq, hψ]
  exact hγ

/-- The decorations are homogeneous. -/
theorem isHomogeneous (hW : CarriesColourings W φ) : W.toDecoratedFoam.IsHomogeneous := fun f =>
  ⟨0, by rw [hW.decoration_eq_one f]; exact MvPolynomial.isHomogeneous_one _ _⟩

/-- A foam that carries a fillable colouring to a fillable one has degree zero. -/
theorem degree_eq_zero (hW : CarriesColourings W φ) {γ : Fin Γ.numEdges → Finset (Fin N)}
    (hγ : IsFillable γ) (hγ' : IsFillable (φ γ)) : W.toDecoratedFoam.degree N = 0 := by
  obtain ⟨c, rfl⟩ := hW.exists_bottom γ hγ.isColouring
  have h := sum_eulerChar_bichrome_of_fillable W c hγ (hW.top_eq c ▸ hγ')
  simp only [hW.eulerChar_eq_zero, Finset.sum_const_zero] at h
  simp [DecoratedFoam.degree, hW.decoration_eq_one, show W.toFoam.degree N = 0 by omega]

/-- The colour matrix is zero off the graph of `φ`. -/
theorem colourMatrix_eq_zero (hW : CarriesColourings W φ)
    {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
    (h : γ' ≠ φ γ) : colourMatrix N W γ γ' = 0 :=
  Finset.sum_eq_zero fun c hc => by
    obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.1 hc).2
    exact absurd (hW.top_eq c) h

/-- The colour matrix is invertible on the graph of `φ` over fillable colourings, at every change
of coefficients. -/
theorem isSpecialUnit_colourMatrix (hW : CarriesColourings W φ)
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : IsFillable γ) (hγ' : IsFillable (φ γ))
    {L : Type*} [Field L] {g : MvPolynomial (Fin N) ℤ →+* L}
    (hg : Function.Injective fun i : Fin N => g (MvPolynomial.X i)) :
    IsSpecialUnit g (colourMatrix N W γ (φ γ)) := by
  classical
  obtain ⟨c, rfl⟩ := hW.exists_bottom γ hγ.isColouring
  have hs : Finset.univ.filter (fun d : Colouring N W.toFoam =>
      W.bottomPigments d = W.bottomPigments c ∧ W.topPigments d = φ (W.bottomPigments c)) = {c} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [hW.top_eq],
      fun d hd => hW.eq_of_bottom d c (Finset.mem_filter.1 hd).2.1⟩
  have hn : W.numerator c = 1 := by
    simp [DecoratedFoam.numerator, hW.decoration_eq_one]
  simp only [colourMatrix, hs, Finset.sum_singleton, hn, map_one, one_mul]
  exact isSpecialUnit_transferWeight hg W c hγ (hW.top_eq c ▸ hγ')

/-- **Two foams that carry the colourings by inverse maps keeping their degrees match them.** -/
theorem exists_matchesColourings (hW : CarriesColourings W φ) (hW' : CarriesColourings W' ψ)
    (hinv : ∀ γ, Γ.IsColouring γ → ψ (φ γ) = γ)
    (hinv' : ∀ γ', Γ'.IsColouring γ' → φ (ψ γ') = γ')
    (hdeg : ∀ γ, Γ.IsColouring γ → Γ'.colouringDegree (φ γ) = Γ.colouringDegree γ) :
    ∃ e, MatchesColourings (N := N) W W' 0 e := by
  classical
  have mem : ∀ {Δ : PlaneWeb} {γ : Fin Δ.numEdges → Finset (Fin N)},
      γ ∈ Δ.colourings N ↔ Δ.IsColouring γ := fun {Δ γ} => by simp [PlaneWeb.colourings]
  have hmoy : Γ'.moyEvaluation N = Γ.moyEvaluation N :=
    Finset.sum_nbij' (j := φ) ψ (fun γ' h' => mem.2 (hW'.isColouring (mem.1 h')))
      (fun γ hγ => mem.2 (hW.isColouring (mem.1 hγ))) (fun γ' h' => hinv' γ' (mem.1 h'))
      (fun γ hγ => hinv γ (mem.1 hγ)) fun γ' h' => by
        rw [← hdeg _ (hW'.isColouring (mem.1 h')), hinv' γ' (mem.1 h')]
  refine ⟨⟨fun γ => ⟨φ γ.1, hW.isColouring γ.2⟩, fun γ' => ⟨ψ γ'.1, hW'.isColouring γ'.2⟩,
    fun γ => Subtype.ext (hinv γ.1 γ.2), fun γ' => Subtype.ext (hinv' γ'.1 γ'.2)⟩,
    by simp [hmoy], hW.isHomogeneous, hW'.isHomogeneous,
    fun γ hf hf' => ⟨hW.degree_eq_zero hf hf',
      (hW'.degree_eq_zero hf' ((hinv γ.1 γ.2).symm ▸ hf)).trans neg_zero.symm⟩,
    fun γ => ?_, fun γ => ?_, fun γ γ' hne => hW.colourMatrix_eq_zero fun e => hne (Subtype.ext e),
    fun γ γ' hne => hW'.colourMatrix_eq_zero fun e => hne (Subtype.ext ?_),
    fun γ hf hf' L _ g hg => ⟨hW.isSpecialUnit_colourMatrix hf hf' hg, ?_⟩⟩
  · obtain ⟨c, hc⟩ := hW.exists_bottom γ.1 γ.2
    exact ⟨c, hc, (hW.top_eq c).trans (congrArg φ hc)⟩
  · obtain ⟨c, hc⟩ := hW'.exists_bottom _ (hW.isColouring γ.2)
    exact ⟨c, hc, ((hW'.top_eq c).trans (congrArg ψ hc)).trans (hinv γ.1 γ.2)⟩
  · show γ'.1 = φ γ.1
    rw [e, hinv' γ'.1 γ'.2]
  · have := hW'.isSpecialUnit_colourMatrix hf' ((hinv γ.1 γ.2).symm ▸ hf) hg
    simp only [Equiv.coe_fn_mk, hinv γ.1 γ.2] at this
    exact this

end CarriesColourings

/-- **Transfer along foams that carry colourings.**  If foams both ways carry the colourings by
inverse maps that keep the degrees of colourings, the two webs have dual families together. -/
theorem CarriesColourings.hasDualFamilies_iff (hW : CarriesColourings W φ)
    (hW' : CarriesColourings W' ψ) (hinv : ∀ γ, Γ.IsColouring γ → ψ (φ γ) = γ)
    (hinv' : ∀ γ', Γ'.IsColouring γ' → φ (ψ γ') = γ')
    (hdeg : ∀ γ, Γ.IsColouring γ → Γ'.colouringDegree (φ γ) = Γ.colouringDegree γ) :
    HasDualFamilies N Γ ↔ HasDualFamilies N Γ' :=
  let ⟨_, he⟩ := hW.exists_matchesColourings hW' hinv hinv' hdeg
  he.hasDualFamilies_iff

/-- Under the same hypotheses the two webs have integral splittings together. -/
theorem CarriesColourings.hasIntegralSplitting_iff (hW : CarriesColourings W φ)
    (hW' : CarriesColourings W' ψ) (hinv : ∀ γ, Γ.IsColouring γ → ψ (φ γ) = γ)
    (hinv' : ∀ γ', Γ'.IsColouring γ' → φ (ψ γ') = γ')
    (hdeg : ∀ γ, Γ.IsColouring γ → Γ'.colouringDegree (φ γ) = Γ.colouringDegree γ) :
    HasIntegralSplitting N Γ ↔ HasIntegralSplitting N Γ' :=
  let ⟨_, he⟩ := hW.exists_matchesColourings hW' hinv hinv' hdeg
  he.hasIntegralSplitting_iff

end GlFoam
