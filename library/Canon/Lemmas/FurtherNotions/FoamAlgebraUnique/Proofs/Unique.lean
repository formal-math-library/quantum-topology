/-
Foam homology is one lasagna algebra.
-/
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Many.StraightSplit
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Product
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Proofs.Many.Merge
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Proofs.Many.Split
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Proofs.OneBall
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Proofs.Transport
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Proofs.Unit

/-!
# Foam homology is one lasagna algebra

The lasagna algebras whose maps are those of foams, by isomorphisms of their modules with the
homology of drawn links, are all isomorphic.  The isomorphism of the modules of a link is read off a
drawing of it.  It commutes with the diagrams with one ball, with the empty ones and with the split
ones, and all diagrams are made from these.

## Main result

* `FoamCat.exists_algebraEquiv`: any two lasagna algebras of foam homology are isomorphic.
-/

open FurtherTheory.TreeChart KhovanovStudies.ProductTheory Lasagna

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {N : ℕ} {A B : Theory.{0} k N}
  {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
    ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}
  {e' : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
    ∀ p : ℤ × ℤ, B.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}

/-- Linear maps that keep the classes of drawn links and commute with the diagrams with one ball
commute with all diagrams. -/
theorem evaluate_comm (he : IsReading A e) (he' : IsReading B e')
    {θ : ∀ K p, A.space K p →ₗ[k] B.space K p}
    (hone : ∀ (K T : SphereLink) (D : Diagram (fun _ : Unit => K) T) (p : ℤ × ℤ) (x : A.space K p),
      θ T _ (A.evaluate D (fun _ => p) fun _ => x) = B.evaluate D (fun _ => p) fun _ => θ K p x)
    (hθ : ∀ X K hK p x, (e' X K hK p (θ K p x)).1 = (e X K hK p x).1) {ι : Type} [Fintype ι]
    [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink} (D : Diagram L T) (d : ι → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) :
    θ T _ (A.evaluate D d v) = B.evaluate D d fun i => θ (L i) (d i) (v i) := by
  suffices h : (prodTheory A B).Keeps (fun K p => (θ K p).graph) D from h.evaluate_comm d v
  apply Theory.keeps_of_generators
  · intro T E hE
    apply Theory.keeps_graph inferInstance
    intro d v
    obtain rfl : d = fun e => e.elim := funext fun e => e.elim
    obtain rfl : v = fun e => e.elim := funext fun e => e.elim
    exact (evaluate_comm_of_isEmpty he he' θ hθ E hE).trans
      (congrArg (B.evaluate E _) (funext fun e => e.elim))
  · intro K T E
    apply Theory.keeps_graph inferInstance
    exact fun d v => hone K T E (d ()) (v ())
  · intro L T E hE
    apply Theory.keeps_of_isSplit
    · intro g hg K K' h p x hx
      exact (congrArg _ hx).trans (transport_comm_of_evaluate_comm θ hone hg h p x.1).symm
    · intro X Y Z L T hX hY hZ E hu hE
      apply Theory.keeps_graph inferInstance
      exact fun d v => evaluate_comm_of_isStraightSplit he he' θ hθ hX hY hZ hu hE d v
    · exact hE

/-- **Foam homology is one lasagna algebra**, up to isomorphism: between any two there are
isomorphisms of all modules that commute with the diffeomorphisms of the sphere and with the maps of
all diagrams. -/
theorem exists_algebraEquiv (hN : 1 ≤ N) (hA : IsFoamKhRAlgebra A) (hB : IsFoamKhRAlgebra B) :
    ∃ θ : ∀ K p, A.space K p ≃ₗ[k] B.space K p,
      (∀ g hg K K' (h : K.IsMappedTo g K') p x,
        θ K' p (A.transport g hg K K' h p x) = B.transport g hg K K' h p (θ K p x)) ∧
      ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}
        (D : Diagram L T) (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        θ T _ (A.evaluate D d v) = B.evaluate D d fun i => θ (L i) (d i) (v i) := by
  obtain ⟨⟨e, h1, h2, h3⟩, e', h1', h2', h3'⟩ := And.intro hA hB
  obtain ⟨θ, hθ, hone⟩ := exists_equiv_of_shells hN h3 h3'
  exact ⟨θ, fun g hg K K' h p x => transport_comm_of_evaluate_comm (fun K p => (θ K p).toLinearMap)
      hone hg h p x,
    fun D d v => evaluate_comm ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ (θ := fun K p => (θ K p).toLinearMap)
      hone hθ D d v⟩

end FoamCat

end
