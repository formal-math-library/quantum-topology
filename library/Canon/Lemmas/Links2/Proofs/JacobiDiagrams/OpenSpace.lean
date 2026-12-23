/-
Open Jacobi diagrams of the proofs inside the official spaces of coloured diagrams.
-/
import Canon.FiniteTypeFoundations.JacobiCategory.DiagramAlgebra
import Canon.Lemmas.SharedLemmasB.JacobiReading.Legs
import Canon.Lemmas.Jacobi.Wheeling.SiteRestrict
import Canon.Lemmas.Links2.Proofs.Jacobi.Spaces
import Canon.Other.Proofs.Lemmas.FiniteType.Wheeling.WheelsIdentity

/-!
# Open Jacobi diagrams with coloured legs

The algebra `Canon.FiniteType.OpenJacobiSpace R C` of the proofs is spanned by the diagrams with
legs coloured by `C` in which every component has a leg. It is a subalgebra of the official algebra
`FiniteTypeFoundations.DiagramSpace R C`, whose diagrams may have components without legs. The
change of colours along a map is the official one, restricted to this subalgebra.

## Main definitions

* `Published2.Links.JacobiDiagrams.ofOpen`: the inclusion, for every commutative ring and every
  type of colours.

## Main statements

* `Published2.Links.JacobiDiagrams.ofOpen_mk`: it takes each diagram to the same diagram.
* `Published2.Links.JacobiDiagrams.ofOpen_injective`: it is injective.
* `Published2.Links.JacobiDiagrams.ofOpen_comp_mapColourHom`: the changes of colours agree.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.JacobiDiagram FiniteTypeFoundations
open Published2.Links.Jacobi (graph Tip kinds toTangle matchingToTangle tangleSpaceEquiv
  toTangleSpace toTangleSpace_mk)

namespace Published2.Links.JacobiDiagrams

universe u

variable {R : Type u} [CommRing R] {C C' : Type}

/-- The colour of a leg of a diagram without skeleton. -/
def tipColour (D : JacobiDiagram (Skeleton.circles 0) C) : Tip D → C :=
  Sum.elim (fun a => (Sum.elim Fin.elim0 Fin.elim0 a.1 : C)) D.colour

/-- Without a skeleton the places for legs are the colours. -/
theorem isPartialInv_sites : Function.IsPartialInv
    (Sum.map (Sum.elim Fin.elim0 Fin.elim0) id : (Skeleton.circles 0).Component ⊕ C → Empty ⊕ C)
    (fun s => some (Sum.map Empty.elim id s)) := by
  rintro ((x | x) | c) (y | c')
  exacts [x.elim0, x.elim0, x.elim0, x.elim0, y.elim, by simp [eq_comm]]

variable (R C)

/-- The official diagrams with places for their legs, as coloured diagrams. -/
def ofSites : TangleSpace R (kinds (Skeleton.circles 0) C false) →ₗ[R]
    BasedSpace R (Empty.elim : Empty → Bool) C :=
  BasedSpace.ofTangle R Empty.elim C ∘ₗ TangleSpace.embedSites R _ _ isPartialInv_sites (by
    rintro ((x | x) | c)
    exacts [x.elim0, x.elim0, rfl])

/-- The inclusion `ofOpen` as a linear map. -/
def ofOpenLinear : OpenJacobiSpace R C →ₗ[R] DiagramSpace R C :=
  ofSites R C ∘ₗ toTangleSpace R false

variable {C}

theorem ofOpenLinear_mk (D : JacobiDiagram (Skeleton.circles 0) C) (h : D.HasNoClosedComponent) :
    ofOpenLinear R C (JacobiModule.mk D h) = DiagramSpace.of R (graph D) (tipColour D) := by
  have e : ofSites R C (TangleSpace.of R _ (toTangle D h)) = BasedSpace.of R _ C
      ((toTangle D h).embedSites isPartialInv_sites).toSupport := by
    rw [ofSites, LinearMap.comp_apply, TangleSpace.embedSites_of, BasedSpace.ofTangle_of]
  refine (congrArg (ofSites R C) (toTangleSpace_mk R (matchingToTangle D h) h)).trans
    (e.trans ((DiagramSpace.basedOf_eq _).trans (congrArg (DiagramSpace.of R (graph D)) ?_)))
  funext l
  refine DiagramSpace.colour_eq_of_mem ?_
  rcases l with ⟨x | x, p⟩ | j
  exacts [x.elim0, x.elim0, (matchingToTangle D h).mem_colour j]

/-- The legs of a disjoint union. -/
def unionTip (D D' : JacobiDiagram (Skeleton.strands 0) C) : Tip D ⊕ Tip D' ≃ Tip (D.stack D') :=
  (Equiv.sumCongr (Equiv.emptySum _ _) (Equiv.emptySum _ _)).trans
    (finSumFinEquiv.trans (Equiv.emptySum _ _).symm)

/-- The disjoint union of the proofs is the official one. -/
theorem graph_stack (D D' : JacobiDiagram (Skeleton.strands 0) C) :
    graph (D.stack D') = ((graph D).sum (graph D')).map
      (Equiv.sumCongr (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin 3))) (unionTip D D')) := by
  set e := Equiv.sumCongr (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin 3))) (unionTip D D')
  have he : ∀ z : D.Ends ⊕ D'.Ends, e (Diagram.sumEquiv _ _ _ _ z) = D.stackEnd D' z := by
    rintro ((⟨v, i⟩ | ⟨⟨x | x, p⟩ | j⟩) | (⟨v, i⟩ | ⟨⟨x | x, p⟩ | j⟩))
    all_goals first | exact x.elim0 | rfl
  refine Diagram.ext fun x => ?_
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨z, rfl⟩ := (Diagram.sumEquiv _ _ _ _).surjective y
  have h₁ : (D.stack D').mate (D.stackEnd D' z) = D.stackEnd D' (Sum.map D.mate D'.mate z) :=
    mate_ofBijection ..
  have h₂ : ((graph D).sum (graph D')).pair (Diagram.sumEquiv _ _ _ _ z) =
      Diagram.sumEquiv _ _ _ _ (Sum.map D.mate D'.mate z) := by
    rcases z with z | z
    exacts [Diagram.sum_pair_inl .., Diagram.sum_pair_inr ..]
  refine (congrArg (D.stack D').mate (he z)).trans (h₁.trans ((he _).symm.trans ?_))
  exact congrArg e (h₂.symm.trans (congrArg _ (e.symm_apply_apply _).symm))

theorem ofOpenLinear_one : ofOpenLinear R C (1 : StarredSpace R (Skeleton.strands 0) C) = 1 := by
  refine (ofOpenLinear_mk R (bare 0 C) JacobiSpace.hasNoClosedComponent_bare).trans ?_
  have h : graph (bare 0 C) = (Diagram.nil (Fin 0) (Fin 0)).map (Equiv.sumCongr (Equiv.prodCongr
      (Equiv.refl (Fin 0)) (Equiv.refl (Fin 3))) (Equiv.emptySum _ _).symm) :=
    Diagram.ext fun x => by rcases x with ⟨v, i⟩ | ⟨⟨x | x, p⟩ | j⟩ <;> exact Fin.elim0 ‹_›
  rw [h, DiagramSpace.one_def]
  exact DiagramSpace.of_map _ _ _ _ _ fun l => l.elim0

theorem ofOpenLinear_mul (a b : StarredSpace R (Skeleton.strands 0) C) :
    ofOpenLinear R C (a * b) = ofOpenLinear R C a * ofOpenLinear R C b := by
  let L : StarredSpace R (Skeleton.strands 0) C →ₗ[R] DiagramSpace R C := ofOpenLinear R C
  refine LinearMap.congr_fun₂ (f := (LinearMap.mul R _).compr₂ L)
    (g := (LinearMap.mul R _).compl₁₂ L L)
    (JacobiModule.linearMap_ext fun D hD => JacobiModule.linearMap_ext fun D' hD' => ?_) a b
  have hL : ∀ (E : JacobiDiagram (Skeleton.strands 0) C) (hE : E.HasNoClosedComponent),
      L (JacobiModule.mk E hE) = DiagramSpace.of R (graph E) (tipColour E) := ofOpenLinear_mk R
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.mul_apply',
    JacobiSpace.mk_mul_mk, hL, hL, hL, DiagramSpace.of_mul_of, graph_stack]
  refine DiagramSpace.of_map _ _ _ _ _ ?_
  rintro ((⟨x | x, p⟩ | j) | (⟨x | x, p⟩ | j))
  exacts [x.elim0, x.elim0, Fin.append_left D.colour D'.colour j, x.elim0, x.elim0,
    Fin.append_right D.colour D'.colour j]

variable (C) in
/-- The inclusion of the algebra of open diagrams of the proofs, in which every component has a leg,
in the official algebra of coloured diagrams. -/
def ofOpen : OpenJacobiSpace R C →ₐ[R] DiagramSpace R C :=
  AlgHom.ofLinearMap (ofOpenLinear R C) (ofOpenLinear_one R) (ofOpenLinear_mul R)

/-- The inclusion takes a diagram to the class of the same graph with the same colours. -/
theorem ofOpen_mk (D : JacobiDiagram (Skeleton.circles 0) C) (h : D.HasNoClosedComponent) :
    ofOpen R C (JacobiModule.mk D h) = DiagramSpace.of R (graph D) (tipColour D) :=
  ofOpenLinear_mk R D h

/-- The inclusion is injective. -/
theorem ofOpen_injective : Function.Injective (ofOpen R C) :=
  ((SharedLemmasB.JacobiReading.ofTangle_injective R _).comp
    (TangleSpace.embedSites_injective ..)).comp (tangleSpaceEquiv R _ C).injective

/-- The change of colours along a map `g` on the open diagrams of the proofs is the official change
of colours along `g`, for every map of types of colours. -/
theorem ofOpen_comp_mapColourHom (g : C → C') :
    (ofOpen R C').comp (OpenJacobiSpace.mapColourHom R g) =
      (DiagramSpace.recolour R g).comp (ofOpen R C) := by
  refine AlgHom.toLinearMap_injective (JacobiModule.linearMap_ext fun D h => ?_)
  refine (congrArg (ofOpen R C') (OpenJacobiSpace.mapColour_mk R g D h)).trans
    ((ofOpen_mk R (D.mapColour g) h).trans ?_)
  refine Eq.trans ?_ (congrArg (DiagramSpace.recolour R g) (ofOpen_mk R D h)).symm
  rw [DiagramSpace.recolour_of]
  refine congrArg (DiagramSpace.of R (graph D)) (funext fun l => ?_)
  rcases l with ⟨x | x, p⟩ | j
  exacts [x.elim0, x.elim0, rfl]

end Published2.Links.JacobiDiagrams
