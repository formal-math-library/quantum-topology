/-
The symbols of the graded components of the final Kontsevich integral, given its invariance and
convergence.
-/
import Canon.Lemmas.Kontsevich.FinalSymbol
import Canon.Lemmas.Kontsevich.Invariance.PushoffAdmissible
import Canon.Lemmas.Kontsevich.Invariance.PushoffDiagram
import Canon.Lemmas.Kontsevich.Invariance.PictureOfKnot
import Canon.Lemmas.Vassiliev.PushoffOrder

/-!
# The symbols of the graded components of the final Kontsevich integral

A singular knot has a positive resolution by horizontal push-offs
(`Vassiliev.exists_isPushoffFrame`). Its corners are isotopic to Morse knots with one height
function, presented by the pictures of an admissible frame of slabs over the edges of the picture
of one corner (`Kontsevich.Invariance.exists_slabFrame_of_singularLink`). With this frame the
alternating sum of the final integrals of the corners is computed in the lowest degree
(`Kontsevich.isSymbol_finalIntegral_of`): the component of degree `n` of the final Kontsevich
integral has the symbol that sends every chord diagram with `n` chords to its class
(`Kontsevich.exists_finalIntegral_isSymbol_of`).
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram Knot Vassiliev Invariance MeasureTheory Set

/-- Every singular knot in `ℝ³` has a positive complete resolution whose corners are isotopic to
Morse knots with one height function that are presented, with the same critical parameters, by
the pictures of an admissible frame of slabs; the heights of the slabs are regular levels of the
corners, and the word of the crossings of the slabs has the chord diagram of the singular
knot. -/
theorem Invariance.exists_slabFrame_of_singularLink (k : ℕ)
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    ∃ (T L : (Fin k → Bool) →
        Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (F : SlabFrame k) (s : Fin (F.c + 1) → ℝ),
      K.IsPositiveResolution T ∧ (∀ ε, (T ε).IsotopicB (L ε)) ∧ (∀ ε, (L ε).IsMorse) ∧
      (∀ ε ε', (L ε).height = (L ε').height) ∧ F.IsAdmissible ∧
      (∀ ε, (F.pic ε).PresentsBy (L ε) s) ∧
      (∀ τ : Fin k → ℝ, (∀ j, τ j ∈ Icc (F.bot (F.ord j)) (F.top (F.ord j))) →
        ∀ j, integral.IsRegularLevel (L fun _ => true) (τ j)) ∧
      wordDiagram F.up F.word = K.chordDiagram := by
  obtain ⟨κ, e, up, ζ, δ, T, hF, hT, hL⟩ := exists_isPushoffFrame K
  choose L hiso hL using hL
  have hh : ∀ ε, (L ε).height = fun _ t => κ t 2 := height_pushoff hF hL
  have hMorse : ∀ ε, (L ε).IsMorse := by
    intro ε i t h
    rw [hh ε] at h ⊢
    exact hF.morse t h
  obtain ⟨M, hPres, -, -⟩ := exists_picture_presents (hMorse fun _ => true)
  obtain ⟨s, hP⟩ := Picture.presents_iff.1 hPres
  obtain ⟨A, B, hA, hB⟩ := exists_edges hF hL hP
  obtain ⟨ord, hord, hanti⟩ := hF.exists_ord
  refine ⟨T, L, pushoffSlabFrame κ _ e up ζ δ (L fun _ => true) M s A B ord, s, hT, hiso,
    hMorse, fun ε ε' => by rw [hh ε, hh ε'],
    isAdmissible_pushoffSlabFrame hF hL hP hA hB hord hanti,
    fun ε => presentsBy_pic hF hL hP A B ord ε,
    fun τ hτ j => isRegularLevel_of_mem_slab hF hL hP (ord j) (hτ j), ?_⟩
  refine (wordDiagram_word_pushoffSlabFrame hF hL hP hA hB hord hanti).trans ?_
  unfold MarkedSingularLink.chordDiagram
  congr 1
  funext l β
  cases β
  · exact Prod.ext (Subsingleton.elim _ _) rfl
  · exact Prod.ext (Subsingleton.elim _ _) rfl

/-- **The symbols of the graded components of the final Kontsevich integral, given its
invariance and convergence.**  Suppose that the final Kontsevich integral takes the same value on
isotopic Morse knots and that the Kontsevich integral of every Morse knot converges. Then there
is a function `J` of all knots whose value on every Morse knot is its final Kontsevich integral,
whose component of degree `n` is, for every `n`, a Vassiliev invariant of order at most `n`, and
the symbol of this component sends every chord diagram with `n` chords to its class. -/
theorem exists_finalIntegral_isSymbol_of
    (hinv : ∀ K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse → K'.IsMorse → K.IsotopicB K' → finalIntegral K = finalIntegral K')
    (hconv : ∀ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse → integral.IsConvergent K) :
    ∃ J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Completed ℂ 1,
      (∀ K, K.IsMorse → J K = finalIntegral K) ∧
      (∀ n, Link.IsVassilievOfOrderLE n fun K => J K n) ∧
      ∀ n, IsSymbol n (fun K => J K n) (unframedClass ℂ n) := by
  obtain ⟨J, hM, hV⟩ := exists_isVassilievOfOrderLE_finalIntegral_of hinv hconv
  exact ⟨J, hM, hV,
    isSymbol_finalIntegral_of hM hV hconv Invariance.exists_slabFrame_of_singularLink⟩

end Kontsevich

end
