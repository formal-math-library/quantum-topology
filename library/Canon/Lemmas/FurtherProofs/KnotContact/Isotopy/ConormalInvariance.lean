/-
Invariance of the Legendrian algebra of the conormal torus.
-/
import Canon.KnotContact.StableTameIsomorphism
import Canon.Lemmas.KnotContact.FramedDifferential
import Canon.Lemmas.NgDGA.IntegerTame
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Isotopic

/-!
# The algebra of the conormal torus is invariant

The Legendrian algebras of the conormal tori of isotopic knots are stable tame isomorphic, if this
is so for small changes of nondegenerate data and over simple folds of the chords.

## Main results

* `KnotContact.isStableTameIsomorphic_of_isotopicB`: invariance under isotopy.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- **The algebra of the conormal torus is invariant**, given regular structures near every
structure, small steps at nondegenerate data, and one step over each simple fold. -/
theorem isStableTameIsomorphic_of_isotopicB
    (hdense : ∀ (R : ℝ) (K : SpaceKnot) (p : Space) (J : Phase → Phase →L[ℝ] Phase),
      HasMorseLinkChords K p → HasSimpleLines (unitConormal K ∪ unitFibre p) →
      IsAdmissible J → (∀ s, ‖K 0 s‖ < R) → ‖p‖ < R → ∃ J' : ℕ → Phase → Phase →L[ℝ] Phase,
        (∀ n, ∃ d, IsFramedDifferential K (J' n) d) ∧ StructureTendsto R J' J)
    (hlocal : ∀ (R : ℝ) (K₀ : SpaceKnot) (J₀ : Phase → Phase →L[ℝ] Phase),
      HasMorseChords K₀ → IsAdmissible J₀ →
      ∀ (K K' : ℕ → SpaceKnot) (J J' : ℕ → Phase → Phase →L[ℝ] Phase)
        (d : ∀ n, ReebChord (K n) → FreeAlgebra Coefficient (ReebChord (K n)))
        (d' : ∀ n, ReebChord (K' n) → FreeAlgebra Coefficient (ReebChord (K' n))),
        KnotTendsto K K₀ → KnotTendsto K' K₀ → StructureTendsto R J J₀ →
        StructureTendsto R J' J₀ → (∀ n, IsFramedDifferential (K n) (J n) (d n)) →
        (∀ n, IsFramedDifferential (K' n) (J' n) (d' n)) →
        ∃ n, IsStableTameIsomorphic ReebChord.degree (d n) ReebChord.degree (d' n))
    (hfold : ∀ (F : ℝ → SpaceKnot) (P : ℝ → Space) (t₀ : ℝ),
      ContDiff ℝ ∞ (fun x : ℝ × ℝ => F x.1 0 x.2) → ContDiff ℝ ∞ P → HasSimpleFolds F P t₀ →
      ¬ HasMorseLinkChords (F t₀) (P t₀) →
      HasSimpleLines (unitConormal (F t₀) ∪ unitFibre (P t₀)) → ∀ ε > 0,
      ∃ t ∈ Ioo (t₀ - ε) t₀, ∃ t' ∈ Ioo t₀ (t₀ + ε), ∃ (J J' : Phase → Phase →L[ℝ] Phase)
        (d : ReebChord (F t) → FreeAlgebra Coefficient (ReebChord (F t)))
        (d' : ReebChord (F t') → FreeAlgebra Coefficient (ReebChord (F t'))),
        IsFramedDifferential (F t) J d ∧ IsFramedDifferential (F t') J' d' ∧
          IsStableTameIsomorphic ReebChord.degree d ReebChord.degree d')
    {K K' : SpaceKnot} (h : K.IsotopicB K') {J J' : Phase → Phase →L[ℝ] Phase}
    {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}
    {d' : ReebChord K' → FreeAlgebra Coefficient (ReebChord K')}
    (hd : IsFramedDifferential K J d) (hd' : IsFramedDifferential K' J' d') :
    IsStableTameIsomorphic ReebChord.degree d ReebChord.degree d' := by
  have hex (K : SpaceKnot) (hK : HasMorseChords K) :
      ∃ p, HasMorseLinkChords K p := by
    obtain ⟨p, h1, h2⟩ := ((ae_forall_ne (K.contDiff 0)).and (ae_footHessian_ne_zero K)).exists
    exact ⟨p, h1, hK, h2⟩
  obtain ⟨p, hp⟩ := hex K hd.1.transverse.1.hasMorseChords
  obtain ⟨p', hp'⟩ := hex K' hd'.1.transverse.1.hasMorseChords
  refine rel_of_isotopicB
    (D := Σ K : SpaceKnot, ReebChord K → FreeAlgebra Coefficient (ReebChord K))
    (rel := fun x y => IsStableTameIsomorphic ReebChord.degree x.2 ReebChord.degree y.2)
    (IsDatum := fun x K _ J => x.1 = K ∧ IsFramedDifferential x.1 J x.2)
    NgDGA.isStableTameIsomorphic_symm NgDGA.isStableTameIsomorphic_trans
    (fun hx => hx.2.1.admissible) (fun R K p J h1 h2 h3 h4 h5 => ?_)
    (fun R K₀ p₀ J₀ h1 h2 K K' p p' J J' x x' h3 h4 _ _ h5 h6 hx hx' => ?_)
    (fun F P t₀ h1 h2 h3 h4 h5 ε hε => ?_) h hp hp' (x := ⟨K, d⟩) (x' := ⟨K', d'⟩) ⟨rfl, hd⟩
    ⟨rfl, hd'⟩
  · obtain ⟨J', h6, h7⟩ := hdense R K p J h1 h2 h3 h4 h5
    exact ⟨J', fun n => (h6 n).imp' (fun d => ⟨K, d⟩) fun d hd => ⟨rfl, hd⟩, h7⟩
  · obtain rfl : K = fun n => (x n).1 := funext fun n => (hx n).1.symm
    obtain rfl : K' = fun n => (x' n).1 := funext fun n => (hx' n).1.symm
    exact hlocal R K₀ J₀ h1.pure h2 _ _ J J' _ _ h3 h4 h5 h6 (fun n => (hx n).2) fun n => (hx' n).2
  · obtain ⟨t, ht, t', ht', J, J', d, d', hd, hd', h6⟩ := hfold F P t₀ h1 h2 h3 h4 h5 ε hε
    exact ⟨t, ht, t', ht', ⟨_, d⟩, ⟨_, d'⟩, J, J', ⟨rfl, hd⟩, ⟨rfl, hd'⟩, h6⟩

end KnotContact

end
