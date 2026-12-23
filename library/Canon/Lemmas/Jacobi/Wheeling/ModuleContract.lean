import Canon.Lemmas.Jacobi.Wheeling.ModuleAssembly
import Canon.Lemmas.Jacobi.Wheeling.ContractAdjunction
import Canon.Lemmas.Jacobi.Wheeling.ContractLocality
import Canon.Lemmas.Jacobi.Wheeling.ContractSites
import Canon.Lemmas.Jacobi.Wheeling.ContractKirchhoff

/-!
# The Wheeling theorem for modules, up to link relators

Let `x`, `y` be plain colours of a set of sites `S`, and let the diagrams on a second set of
sites `T` be read in `S` in two ways, which differ at one colour `a` of `T` only: with the legs
of colour `a` at a plain colour, and with these legs on a strand. If the product of the kernels
of the Wheeling theorem at `x` and `y` and the doubling of the kernel at `x` agree up to link
relators, then `χ ∘ ∂_Ω` at the colour `a` carries the disjoint union of an open diagram `b`
and `w` to the product of `χ (∂_Ω b)`, placed on the strand, and `χ (∂_Ω w)`, up to link
relators at a second colour of `T`: this is the assembly of `ModuleAssembly.lean` for the
contraction of the colour `y` with the colour of the legs of colour `a`.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram GradedCompletion

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  {T : Type} [DecidableEq T] (κT κT' : T → SiteKind)
  {e e' : T → S} {r r' : S → Option T} (h : Function.IsPartialInv e r)
  (h' : Function.IsPartialInv e' r') (he : ∀ s, κ (e s) = κT s) (he' : ∀ s, κ (e' s) = κT' s)
  {x y : S} {a q : T}

include h he in
/-- **The Wheeling theorem for modules, up to link relators.** Let the diagrams on `T` be read
in `S` along `e`, with the legs of the plain colour `a` at the plain colour `e a`, and along
`e'`, with these legs on the strand `e' a`, the two readings agreeing at the other sites, and
let every site `e s` be `e a` or the plain colour `e' q`. Let `x` and `y` be two further plain
colours of `S`. If the product of the kernels `Ω(x) · exp X` and `Ω(y) · exp Y` of the strand
`e' a` and the doubling of the first agree, term by term, up to link relators at `x` and `y`,
then `χ ∘ ∂_Ω` at `a` carries the disjoint union of an open diagram `b` and `w` to the product
of `χ (∂_Ω b)`, placed on the strand, and `χ (∂_Ω w)`, up to link relators at `e' q`. -/
theorem symmetrizationAt_wheelingMap_union_sub_mem_linkRelators
    (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)
    (hq : κ (e' q) = SiteKind.asterisk) (ha : κT a = SiteKind.asterisk)
    (ha' : κT' a = SiteKind.interval) (hκT' : ∀ s, s ≠ a → κT' s = κT s)
    (hzx : e' a ≠ x) (hzy : e' a ≠ y) (hxy : x ≠ y) (hxa : x ≠ e a) (hya : y ≠ e a)
    (hza : e' a ≠ e a) (hxq : x ≠ e' q) (hyq : y ≠ e' q) (hzq : e' a ≠ e' q)
    (haq : e a ≠ e' q) (hee' : ∀ s, s ≠ a → e' s = e s) (hry : r y = none)
    (hrz : r (e' a) = none) (hrange : ∀ s, e s = e a ∨ e s = e' q)
    (hI : ∀ d, component (degreePart k κ) d (kernel k κ (e' a) x hzx hx *
          kernel k κ (e' a) y hzy hy)
        - component (degreePart k κ) d
            (doublingSeries k κ x y hx hy (kernel k κ (e' a) x hzx hx))
      ∈ linkRelators κ x ⊔ linkRelators κ y)
    (b : OpenSpace k) (w : TangleSpace k κT) :
    embedSites k κT' κ h' he'
          (symmetrizationAt k a κT κT' (Or.inl ⟨ha, ha'⟩) hκT'
            (wheelingMap k a (Or.inl ha) (union k κT a (Or.inl ha) b w)))
        - placeAt k κ (e' a) ((he' a).trans ha')
            (symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
              (fun _ : Unit => SiteKind.interval) (Or.inl ⟨rfl, rfl⟩)
              (fun t ht => absurd (Subsingleton.elim t ()) ht)
              (wheelingMap k () (Or.inl rfl) b)) *
          embedSites k κT' κ h' he'
            (symmetrizationAt k a κT κT' (Or.inl ⟨ha, ha'⟩) hκT'
              (wheelingMap k a (Or.inl ha) w))
      ∈ linkRelators κ (e' q) :=
  symmetrizationAt_wheelingMap_union_sub_mem_of_contraction k κ κT κT' h h' he he' hzy hy ha ha'
    hκT' (contract κ y (e a) hy ((he a).trans ha))
    (contract_struts_mul_embedSites k κ κT κT' h h' he he' hzy hy ha ha' hκT' rfl hee' hry hrz)
    (contract_colourHom_mul κ y (e a) hy ((he a).trans ha) hya) hzx hx hxy
    (contract_colourHom_mul_right κ y (e a) hy ((he a).trans ha) hya)
    ((he' a).trans ha') hq hxa hya hza hxq hyq hzq hry (linkRelators κ (e' q)) hI
    (fun _ f hgy hgt => contract_mul_of_legFree_eq_left κ y (e a) hy ((he a).trans ha) hgy hgt f)
    (fun c _ hR => legFree_mem_linkRelators κ (Or.inl hx)
      (diffOp_mem_linkRelators κ hxy (Or.inl hx) c hR))
    (fun _ w hR => contract_legFree_legFree_mul_embedSites_mem κ hy ((he a).trans ha) hq hya hyq
      haq κT h he hrange hR w)
    b w

end TangleSpace

end Jacobi

end
