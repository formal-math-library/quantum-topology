/-
Two lasagna algebras that are `KhR₂` agree on links and cobordisms.
-/
import Canon.Lemmas.Lasagna.FoamReading
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Proofs.OneBall

/-!
# One `KhR₂` of links and cobordisms

The lasagna algebras of `gl₂` Khovanov–Rozansky homology are given by properties.  These leave one
homology of framed links in the 3-sphere, with one map for every framed cobordism: that of foams,
which has the properties.

## Main result

* `Lasagna.Theory.IsKhRTwo.exists_equiv`: any two of these algebras have isomorphic modules, and the
  isomorphisms commute with diffeomorphisms of the sphere and with the maps of cobordisms.
-/

open FoamCat

noncomputable section

namespace Lasagna.Theory

variable {k : Type} [CommRing k] {A B : Theory.{0} k 2}

/-- A functorial foam reading in the degrees used for all `N`. -/
theorem FoamReading.IsFunctorial.exists_shells {e : A.FoamReading} (he : e.IsFunctorial) :
    ∃ e' : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
        ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part 2 k X.diagram (framedDegree 2 X p),
      ∀ X Y K K' hK hK' S f (E : Diagram (fun _ : Unit => K) K'), IsOrientedShellOver E S →
        IsMovieMap 2 k X Y S f → ∀ p x,
          (e' Y K' hK' _ (A.evaluate E (fun _ => p) fun _ => x)).1 = f (e' X K hK p x).1 := by
  let e' (X : DrawnLink) (K : SphereLink) (hK : IsVerticalLink K X.link) (p : ℤ × ℤ) :
      A.space K p ≃ₗ[k] KhR.part 2 k X.diagram (framedDegree 2 X p) :=
    (e X K (isVerticalMirror_mirror_iff.2 hK) p).trans
      (LinearEquiv.ofEq _ _ (congrArg _ (foamDegree_eq_framedDegree X p)))
  have h (X K hK p x) : (e' X K hK p x).1 = (e X K (isVerticalMirror_mirror_iff.2 hK) p x).1 :=
    LinearEquiv.coe_ofEq_apply (congrArg _ (foamDegree_eq_framedDegree X p)) _
  refine ⟨e', fun X Y K K' hK hK' S f E hE hf p x => (h Y K' hK' _ _).trans ?_⟩
  exact (he X Y K K' _ _ S f E (isUprightShellOf_iff.2 hE) hf p x).trans
    (congrArg f (h X K hK p x).symm)

/-- **Any two lasagna algebras of `KhR₂` agree on links and cobordisms**: between their modules
there are isomorphisms that commute with the diffeomorphisms of the 3-sphere and with the maps of
all diagrams with one ball. -/
theorem IsKhRTwo.exists_equiv (hA : A.IsKhRTwo) (hB : B.IsKhRTwo) :
    ∃ θ : ∀ K p, A.space K p ≃ₗ[k] B.space K p,
      (∀ g hg K K' (h : K.IsMappedTo g K') p x,
        θ K' p (A.transport g hg K K' h p x) = B.transport g hg K K' h p (θ K p x)) ∧
      ∀ (K T : SphereLink) (D : Diagram (fun _ : Unit => K) T) (p : ℤ × ℤ) (x : A.space K p),
        θ T _ (A.evaluate D (fun _ => p) fun _ => x) =
          B.evaluate D (fun _ => p) fun _ => θ K p x := by
  obtain ⟨⟨⟨_, he⟩, -⟩, ⟨_, he'⟩, -⟩ := And.intro hA hB
  obtain ⟨⟨_, h⟩, _, h'⟩ := And.intro he.exists_shells he'.exists_shells
  obtain ⟨θ, -, hone⟩ := exists_equiv_of_shells one_le_two h h'
  exact ⟨θ, fun g hg K K' hK p x =>
    transport_comm_of_evaluate_comm (fun K p => (θ K p).toLinearMap) hone hg hK p x, hone⟩

end Lasagna.Theory

end
