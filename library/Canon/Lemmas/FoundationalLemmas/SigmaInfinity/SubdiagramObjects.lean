import Canon.AlgebraicTopology.SimplicialSet.UnitSquare
import Canon.Lemmas.InfinityCat.CoherentStrictSquare
import Canon.Lemmas.InfinityCat.Subdiagram.Products

/-!
# Subdiagrams given by subobjects of Kan complexes

A morphism into each Kan complex gives a family on every diagram of spaces, whose morphism at a
vertex depends only on the object there, so that the subdiagrams of diagrams that agree on a
shape agree there.  If the morphisms are natural for the maps of a commutative square, the
subdiagram of the strict square is again a strict square.

Properties of maps pass to subobjects that are stable under the data witnessing them:
contractibility, being a Kan fibration, being a fibre product.

## Main definitions and results

* `objectFamily`, `edgeHom`, `Occurs`, with `occurs_strictSquare`.
* `diagramMap_strictSquare`: subdiagrams of strict squares.
* `edgeMap_diagramMap`: the maps of spaces of a subdiagram.
* `exists_contraction_of_restrict`, `fibration_of_restrict`, `isPullback_of_restrict`.
-/

universe w u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat CoherentNerve CoherentNerve.Subdiagram HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

attribute [local instance 2000] Preorder.smallCategory

variable {K L : SSet.{u + 1}} (A : Kan.{u} → Kan.{u}) (ι : ∀ X, A X ⟶ X)

/-- The family on a diagram of spaces whose morphism at a vertex is the one of its object. -/
abbrev objectFamily (q : K ⟶ SimplicialNerve Kan.{u}) : Family q where
  obj a := A (objAt q a)
  hom a := ι (objAt q a)

variable {A ι}

/-- Subdiagrams given by subobjects restrict along maps of shapes. -/
theorem comp_diagramMap_objectFamily (g : L ⟶ K) {q : K ⟶ SimplicialNerve Kan.{u}}
    {q' : L ⟶ SimplicialNerve Kan.{u}} (h : g ≫ q = q') (hq : (objectFamily A ι q).IsClosed)
    (hq' : (objectFamily A ι q').IsClosed) : g ≫ diagramMap hq = diagramMap hq' := by
  subst h
  exact comp_diagramMap hq g

/-- The chain with the only path from the first to the last vertex of an edge. -/
abbrev edgeChain :
    (Chains (⟨0⟩ : ULift.{u} (Fin 2)) (⟨1⟩ : ULift.{u} (Fin 2))).obj (op ⦋0⦌) :=
  nerveEquiv.symm SSet.edgePath

/-- The map of Kan complexes at an edge of the shape of a diagram. -/
def edgeHom (q : K ⟶ SimplicialNerve Kan.{u}) (σ : K _⦋1⦌) :
    objAt q (vert (n := op ⦋1⦌) σ (⟨0⟩ : ULift.{u} (Fin 2))) ⟶
      objAt q (vert (n := op ⦋1⦌) σ (⟨1⟩ : ULift.{u} (Fin 2))) :=
  (homEquiv' _ _).symm (arrowValue q (n := op ⦋1⦌) σ ⟨0⟩ ⟨1⟩ edgeChain)

/-- A map of Kan complexes occurs at an edge of a diagram. -/
def Occurs (q : K ⟶ SimplicialNerve Kan.{u}) {X Y : Kan.{u}} (f : X ⟶ Y) : Prop :=
  ∃ σ : K _⦋1⦌, (⟨X, Y, f⟩ : Σ P Q : Kan.{u}, P ⟶ Q) = ⟨_, _, edgeHom q σ⟩

/-- A map that occurs in a restriction of a diagram occurs in the diagram. -/
theorem Occurs.of_comp {q : K ⟶ SimplicialNerve Kan.{u}} {g : L ⟶ K} {X Y : Kan.{u}}
    {f : X ⟶ Y} (h : Occurs (g ≫ q) f) : Occurs q f := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨g.app _ σ, hσ.trans ?_⟩
  exact congrArg (fun x : Σ P Q : Kan.{u}, (sHom P Q).obj (op ⦋0⦌) =>
      (⟨x.1, x.2.1, (homEquiv' x.1 x.2.1).symm x.2.2⟩ : Σ P Q : Kan.{u}, P ⟶ Q))
    (mk_arrowValue_comp (p := q) g (n := op ⦋1⦌) σ ⟨0⟩ ⟨1⟩ edgeChain)

/-- The edge of the square between comparable corners. -/
abbrev squareEdge (c c' : Fin 2 × Fin 2) (h : c ≤ c') :
    ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌ :=
  (stdSimplex.edge 1 c.1 c'.1 h.1, stdSimplex.edge 1 c.2 c'.2 h.2)

/-- The value of a strict square at a chain between two vertices of a simplex. -/
theorem mk_arrowValue_strictSquare (S : Fin 2 × Fin 2 ⥤ Kan.{u}) {n : SimplexCategoryᵒᵖ}
    (x : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).obj n)
    (i j : ULift.{u} (Fin (n.unop.len + 1))) {d : SimplexCategoryᵒᵖ} (w : (Chains i j).obj d)
    (h : squareVertices x i.down ≤ squareVertices x j.down) :
    (⟨_, _, arrowValue (CoherentNerve.strictSquare S) x i j w⟩ :
        Σ P Q : Kan.{u}, (sHom P Q).obj d) =
      ⟨S.obj (squareVertices x i.down), S.obj (squareVertices x j.down),
        constSimplex (S.map (homOfLE h)) d⟩ := by
  refine (mk_arrowValue (CoherentNerve.strictSquare S) x i j w).trans ?_
  refine (congrArg (fun y => (⟨_, _, y⟩ : Σ P Q : Kan.{u}, (sHom P Q).obj d))
    (constMap_app (CoherentNerve.down.{u} _ ⋙ (squareVertices x).monotone.functor ⋙ S)
      (SimplicialThickening.mk i) (SimplicialThickening.mk j) (Chains.le_of_chain w) d w)).trans ?_
  rfl

/-- The maps of a commutative square occur in its strict square. -/
theorem occurs_strictSquare (S : Fin 2 × Fin 2 ⥤ Kan.{u}) {c c' : Fin 2 × Fin 2} (h : c ≤ c') :
    Occurs (CoherentNerve.strictSquare S) (S.map (homOfLE h)) := by
  have e₀ : squareVertices (squareEdge.{u} c c' h) 0 = c := rfl
  have e₁ : squareVertices (squareEdge.{u} c c' h) 1 = c' := rfl
  have hle : squareVertices (squareEdge.{u} c c' h) 0 ≤ squareVertices (squareEdge.{u} c c' h) 1 :=
    h
  refine ⟨squareEdge c c' h, Eq.symm ((congrArg (fun x : Σ P Q : Kan.{u}, (sHom P Q).obj (op ⦋0⦌) =>
      (⟨x.1, x.2.1, (homEquiv' x.1 x.2.1).symm x.2.2⟩ : Σ P Q : Kan.{u}, P ⟶ Q))
    (mk_arrowValue_strictSquare S (squareEdge c c' h) (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩
      edgeChain hle)).trans ?_)⟩
  refine congrArg (fun g => (⟨_, _, g⟩ : Σ P Q : Kan.{u}, P ⟶ Q)) ?_
  exact ((homEquiv' _ _).symm_apply_eq).2 (constSimplex_zero _)

/-- The subdiagram of a strict square along morphisms natural for its maps is a strict square. -/
theorem diagramMap_strictSquare {S S' : Fin 2 × Fin 2 ⥤ Kan.{u}}
    (hG : (objectFamily A ι (CoherentNerve.strictSquare S)).IsClosed)
    (hobj : ∀ c, S'.obj c = A (S.obj c))
    (hmap : ∀ {c c' : Fin 2 × Fin 2} (f : c ⟶ c'),
      S'.map f ≫ eqToHom (hobj c') ≫ ι (S.obj c') = (eqToHom (hobj c) ≫ ι (S.obj c)) ≫ S.map f) :
    diagramMap hG = CoherentNerve.strictSquare S' := by
  ext n x
  refine enrichedFunctor_ext_of_sigma (K := SimplicialThickening (ULift.{u} (Fin _)))
    fun i j d w => ?_
  have hle : squareVertices x i.as.down ≤ squareVertices x j.as.down :=
    (squareVertices x).monotone (Chains.le_of_chain w : i.as ≤ j.as)
  refine Eq.trans ?_ ((mk_arrowValue_strictSquare S' x i.as j.as w hle).symm.trans
    (mk_arrowValue _ x i.as j.as w))
  have hι : ∀ (l : ULift.{u} (Fin (n.unop.len + 1))),
      (⟨A (objAt (CoherentNerve.strictSquare S) (vert x l)), _,
        ι (objAt (CoherentNerve.strictSquare S) (vert x l))⟩ : Σ P Q : Kan.{u}, P ⟶ Q) =
      ⟨S'.obj (squareVertices x l.down), _,
        eqToHom (hobj _) ≫ ι (S.obj (squareVertices x l.down))⟩ := by
    intro l
    refine (congrArg (fun X => (⟨A X, X, ι X⟩ : Σ P Q : Kan.{u}, P ⟶ Q))
      (valueAt_obj (CoherentNerve.strictSquare S) x l).symm).trans ?_
    have key : ∀ {P P' Q : Kan.{u}} (e : P' = P) (g : P ⟶ Q),
        (⟨P, Q, g⟩ : Σ P Q : Kan.{u}, P ⟶ Q) = ⟨P', Q, eqToHom e ≫ g⟩ := by
      intro P P' Q e g
      subst e
      simp
    exact key (hobj _) _
  refine sigma_eq_of_lift (hι i.as) (hι j.as)
    (mk_arrowValue_strictSquare S x i.as j.as w hle) (hG.cancel _ _ d)
    (isLift_lift hG x i.as j.as w) (y' := constSimplex (S'.map (homOfLE hle)) d) ?_
  change (sHomComp _ _ _).app d (_, _) = (sHomComp _ _ _).app d (_, _)
  rw [sHomComp_constSimplex, sHomComp_constSimplex, hmap]

/-- The map of spaces at an edge of a subdiagram commutes with the morphisms of the family. -/
theorem edgeMap_diagramMap {q : K ⟶ SimplicialNerve Kan.{u}} {F : Family q} (hF : F.IsClosed)
    (σ : K _⦋1⦌) :
    ∃ f : F.obj (vert (n := op ⦋1⦌) σ (⟨0⟩ : ULift.{u} (Fin 2))) ⟶
        F.obj (vert (n := op ⦋1⦌) σ (⟨1⟩ : ULift.{u} (Fin 2))),
      SSet.infinityCategoryOfSpaces.edgeMap ((diagramMap hF).app _ σ) = f.hom ∧
        f.hom ≫ (F.hom _).hom = (F.hom _).hom ≫ (edgeHom q σ).hom :=
  ⟨_, rfl, hom_comm_of_sComp_eq (isLift_lift hF (n := op ⦋1⦌) σ ⟨0⟩ ⟨1⟩ _)⟩

/-- A property of maps of simplicial sets that does not see equalities of their ends holds of
the map of spaces at an edge of a diagram when it holds of the map at that edge. -/
theorem edgeHom_of_edgeMap (P : ∀ {X Y : SSet.{u}}, (X ⟶ Y) → Prop)
    (q : K ⟶ SimplicialNerve Kan.{u}) (σ : K _⦋1⦌)
    (h : P (SSet.infinityCategoryOfSpaces.edgeMap (q.app _ σ))) : P (edgeHom q σ).hom := by
  have key : ∀ {X Y : Kan.{u}} {X' Y' : Kan.{u}} (hX : X = X') (hY : Y = Y')
      (x : (sHom X Y).obj (op ⦋0⦌)) (x' : (sHom X' Y').obj (op ⦋0⦌)),
      (⟨X, Y, x⟩ : Σ P Q : Kan.{u}, (sHom P Q).obj (op ⦋0⦌)) = ⟨X', Y', x'⟩ →
      P ((homEquiv' X Y).symm x).hom → P ((homEquiv' X' Y').symm x').hom := by
    intro X Y X' Y' hX hY x x' e
    subst hX hY
    cases eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 e).2)).2
    exact id
  exact key (valueAt_obj q (n := op ⦋1⦌) σ ⟨0⟩) (valueAt_obj q (n := op ⦋1⦌) σ ⟨1⟩) _ _
    (mk_arrowValue q (n := op ⦋1⦌) σ ⟨0⟩ ⟨1⟩ edgeChain).symm h

variable {U W U' W' : SSet.{u}}

/-- A contraction of a simplicial set that keeps a subobject contracts it. -/
theorem exists_contraction_of_restrict {A : SSet.{u}} (j : A ⟶ U)
    (hj : ∀ e, Function.Injective (j.app e)) (x : U _⦋0⦌) (hx : x ∈ Set.range (j.app (op ⦋0⦌)))
    (H : SSet.Homotopy (SSet.const x) (𝟙 U))
    (hH : ∀ e a t, H.h.app e (j.app e a, t) ∈ Set.range (j.app e)) :
    ∃ a : A _⦋0⦌, Nonempty (SSet.Homotopy (SSet.const a) (𝟙 A)) := by
  obtain ⟨a, rfl⟩ := hx
  have : Mono j := by
    have : ∀ e, Mono (j.app e) := fun e => (mono_iff_injective _).2 (hj e)
    exact NatTrans.mono_of_mono_app j
  obtain ⟨H', hH'⟩ := exists_lift_of_forall_mem_range j hj ((j ▷ Δ[1]) ≫ H.h)
    fun e y => hH e y.1 y.2
  refine ⟨a, ⟨SSet.RelativeMorphism.Homotopy.mk H' ?_ ?_ ?_⟩⟩
  · rw [← cancel_mono j, Category.assoc, hH', SSet.ι₀_comp_assoc, H.h₀]
    exact (SSet.comp_const _ _).trans (SSet.const_comp _ _).symm
  · rw [← cancel_mono j, Category.assoc, hH', SSet.ι₁_comp_assoc, H.h₁, Category.comp_id]
    exact (Category.id_comp _).symm
  · ext n ⟨⟨y, hy⟩, _⟩
    exact hy.elim

/-- A Kan fibration restricted to subobjects in which its horn fillers can be chosen is a Kan
fibration. -/
theorem fibration_of_restrict {f : U ⟶ W} [Fibration f] {f' : U' ⟶ W'} (jX : U' ⟶ U) (jY : W' ⟶ W)
    (hX : ∀ e, Function.Injective (jX.app e)) (hY : ∀ e, Function.Injective (jY.app e))
    (hf : f' ≫ jY = jX ≫ f)
    (hfill : ∀ (n : ℕ) (k : Fin (n + 2)) (x : U _⦋n + 1⦌),
      (∀ c, c ≠ k → U.map (SimplexCategory.δ c).op x ∈ Set.range (jX.app (op ⦋n⦌))) →
      f.app _ x ∈ Set.range (jY.app (op ⦋n + 1⦌)) →
      ∃ z, (∀ c, c ≠ k → U.map (SimplexCategory.δ c).op (jX.app (op ⦋n + 1⦌) z) =
          U.map (SimplexCategory.δ c).op x) ∧
        f.app _ (jX.app (op ⦋n + 1⦌) z) = f.app _ x) :
    Fibration f' := by
  rw [HomotopicalAlgebra.fibration_iff]
  intro _ _ _ hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine ⟨fun {t b} sq => ?_⟩
  have sq' : CommSq (t ≫ jX) Λ[n + 1, k].ι f (b ≫ jY) :=
    ⟨by rw [Category.assoc, ← hf, sq.w_assoc]⟩
  let x : U _⦋n + 1⦌ := SSet.yonedaEquiv sq'.lift
  have hface : ∀ (c : Fin (n + 2)) (hc : c ≠ k),
      U.map (SimplexCategory.δ c).op x = jX.app _ (t.app _ (horn.face k c hc)) := fun c hc => by
    refine ((ι_comp_yonedaEquiv_symm_app_face k c hc x).symm.trans ?_)
    rw [Equiv.symm_apply_apply, sq'.fac_left]
    rfl
  have hfx : f.app _ x = jY.app _ (SSet.yonedaEquiv b) := by
    rw [← SSet.yonedaEquiv_comp, sq'.fac_right, SSet.yonedaEquiv_comp]
  obtain ⟨z, hz, hfz⟩ := hfill n k x (fun c hc => ⟨_, (hface c hc).symm⟩) ⟨_, hfx.symm⟩
  refine ⟨⟨⟨SSet.yonedaEquiv.symm z, ?_, ?_⟩⟩⟩
  · refine horn.hom_ext _ _ fun c hc => hX _ ?_
    refine Eq.trans ?_ ((hz c hc).trans (hface c hc))
    refine (congrArg (jX.app _) (ι_comp_yonedaEquiv_symm_app_face k c hc z)).trans ?_
    exact NatTrans.naturality_apply jX _ z
  · refine SSet.yonedaEquiv.injective (hY _ ?_)
    refine Eq.trans ?_ (hfz.trans hfx)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact congrArg (fun φ : U' ⟶ W => φ.app _ z) hf

/-- A fibre product restricted to subobjects in which the chosen points of the product lie is a
fibre product. -/
theorem isPullback_of_restrict {P Q R P' Q' R' : SSet.{u}} {ip : U ⟶ P} {iq : U ⟶ Q} {p : P ⟶ R}
    {q : Q ⟶ R} (h : IsPullback ip iq p q) {ip' : U' ⟶ P'} {iq' : U' ⟶ Q'} {p' : P' ⟶ R'}
    {q' : Q' ⟶ R'} {jX : U' ⟶ U} {jP : P' ⟶ P} {jQ : Q' ⟶ Q} (jR : R' ⟶ R)
    (hX : ∀ e, Function.Injective (jX.app e)) (hP : ∀ e, Function.Injective (jP.app e))
    (hQ : ∀ e, Function.Injective (jQ.app e)) (hR : ∀ e, Function.Injective (jR.app e))
    (hip : ip' ≫ jP = jX ≫ ip) (hiq : iq' ≫ jQ = jX ≫ iq) (hp : p' ≫ jR = jP ≫ p)
    (hq : q' ≫ jR = jQ ≫ q)
    (hmem : ∀ e x, ip.app e x ∈ Set.range (jP.app e) → iq.app e x ∈ Set.range (jQ.app e) →
      x ∈ Set.range (jX.app e)) :
    IsPullback ip' iq' p' q' := by
  refine IsPullback.of_forall_isPullback_app fun e => (Limits.Types.isPullback_iff _ _ _ _).2 ?_
  have happ : ∀ {L M N : SSet.{u}} {a : L ⟶ M} {b : M ⟶ N} {φ : L ⟶ N}, a ≫ b = φ → ∀ z,
      b.app e (a.app e z) = φ.app e z := fun h z => congrArg (fun ψ => ψ.app e z) h
  have he := h.map ((evaluation _ (Type u)).obj e)
  refine ⟨?_, fun z₁ z₂ hz => hX e ?_, fun a b hab => ?_⟩
  · ext z
    refine hR e ?_
    refine (happ hp _).trans (((congrArg (p.app e) (happ hip z))).trans (Eq.trans ?_
      ((happ hq _).trans (congrArg (q.app e) (happ hiq z))).symm))
    exact congrArg (fun ψ => ψ.app e (jX.app e z)) h.w
  · refine Limits.Types.ext_of_isPullback he ?_ ?_
    · exact (happ hip z₁).symm.trans ((congrArg (jP.app e) hz.1).trans (happ hip z₂))
    · exact (happ hiq z₁).symm.trans ((congrArg (jQ.app e) hz.2).trans (happ hiq z₂))
  · obtain ⟨x, hxP, hxQ⟩ := Limits.Types.exists_of_isPullback he (jP.app e a) (jQ.app e b)
      ((happ hp a).symm.trans ((congrArg (jR.app e) hab).trans (happ hq b)))
    obtain ⟨z, rfl⟩ := hmem e x ⟨a, hxP.symm⟩ ⟨b, hxQ.symm⟩
    exact ⟨z, hP e ((happ hip z).trans hxP), hQ e ((happ hiq z).trans hxQ)⟩

end FoundationalLemmas.SigmaInfinity

end
