import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.FirstClasses
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Small
import Canon.Lemmas.Links2.LocalCoefficients.Chains
import Canon.Published2.LocalCoefficients.Subspace

/-!
# Local systems with one module, given by an automorphism on each singular edge

In the proof that the one-loop torsion is invariant, a local system on a space `X` has one module
`V` for all points, and an automorphism of `V` for each singular edge of `X`, with one condition
for each singular triangle.  It is an official system of local coefficients all of whose fibres
are `V`, and it has the same singular chains, with the same boundary and the same small chains.

## Main definitions

* `Published2.Links.LocalCoefficients.system`: the official system of a local system.
* `Published2.Links.LocalCoefficients.systemOfSystem`: every official system whose fibres are
  isomorphic to `V` arises, up to isomorphism.
* `Published2.Links.LocalCoefficients.singularChainEquiv`: the singular chains agree.
-/

noncomputable section

open CategoryTheory SingularSubdivision

universe u v w

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients SpineCalculus.Singular

variable {R : Type v} [CommRing R] {V : Type w} [AddCommGroup V] [Module R V] {X : Type u}
  [TopologicalSpace X]

/-- The official system of local coefficients of a local system with module `V`: every fibre is
`V`, and the class of a path acts by the automorphism of the path. -/
def system (ℒ : SpineCalculus.Singular.LocalSystem R V X) :
    Published2.LocalCoefficients.LocalSystem.{u, v, w} R X where
  obj _ := ModuleCat.of R V
  map q := ModuleCat.ofHom (ℒ.pathVal q).toLinearMap
  map_id x := ModuleCat.hom_ext (congrArg LinearEquiv.toLinearMap (ℒ.val_pathEdge_refl x.as))
  map_comp γ δ := _root_.Quotient.inductionOn₂ γ δ fun p q =>
    ModuleCat.hom_ext (congrArg LinearEquiv.toLinearMap (ℒ.val_pathEdge_trans p q))

/-! ### Every system with isomorphic fibres arises -/

section Converse

variable (L : Published2.LocalCoefficients.LocalSystem.{u, v, w} R X)
  (e : ∀ x : FundamentalGroupoid X, L.obj x ≃ₗ[R] V)

/-- The action of a class of paths on `V`, when every fibre of a system is identified with `V`. -/
def classAction {a b : X} (q : Path.Homotopic.Quotient a b) : V ≃ₗ[R] V :=
  (e ⟨a⟩).symm ≪≫ₗ (asIso (L.map (FundamentalGroupoid.fromPath q))).toLinearEquiv ≪≫ₗ e ⟨b⟩

/-- The action of a path depends on its points only. -/
theorem classAction_congr {a b a' b' : X} (p : Path a b) (q : Path a' b') (h : ∀ t, p t = q t) :
    classAction L e (.mk p) = classAction L e (.mk q) := by
  obtain rfl : a = a' := p.source.symm.trans ((h 0).trans q.source)
  obtain rfl : b = b' := p.target.symm.trans ((h 1).trans q.target)
  obtain rfl : p = q := Path.ext (funext h)
  rfl

/-- A concatenation of paths acts by the composite. -/
theorem classAction_trans {a b c : X} (p : Path a b) (q : Path b c) :
    classAction L e (.mk (p.trans q)) = (classAction L e (.mk p)).trans (classAction L e (.mk q)) := by
  refine LinearEquiv.ext fun x => congrArg (e ⟨c⟩) ?_
  refine (ConcreteCategory.congr_hom (L.map_comp (FundamentalGroupoid.fromPath (.mk p))
    (FundamentalGroupoid.fromPath (.mk q))) _).trans ?_
  refine congrArg (L.map (FundamentalGroupoid.fromPath (.mk q))).hom ?_
  exact ((e ⟨b⟩).symm_apply_apply _).symm

/-- The local system with module `V` of a system all of whose fibres are identified with `V`. -/
def ofSystem : SpineCalculus.Singular.LocalSystem R V X where
  val σ := classAction L e (.mk (edgeAsPath σ))
  val_triangle σ := by
    have : ContractibleSpace (Splx 2) := (convex_splx 2).contractibleSpace ⟨_, (vertices 2 0).2⟩
    have hv : ∀ i j, face 1 i (vertices 1 j) = vertices 2 (i.succAbove j) := fun i j => by
      rw [face_eq_affine]
      exact affine_vertex _ j
    have hP : ∀ i a b, i.succAbove 0 = a → i.succAbove 1 = b →
        ∃ P : Path (vertices 2 a) (vertices 2 b), classAction L e
          (.mk (edgeAsPath (σ.comp (face 1 i)))) = classAction L e (.mk (P.map σ.continuous)) := by
      rintro i _ _ rfl rfl
      exact ⟨(edgeAsPath (face 1 i)).cast (hv i 0).symm (hv i 1).symm,
        classAction_congr L e _ _ fun t => rfl⟩
    obtain ⟨P1, h1⟩ := hP 1 0 2 rfl rfl
    obtain ⟨P2, h2⟩ := hP 2 0 1 rfl rfl
    obtain ⟨P0, h0⟩ := hP 0 1 2 rfl rfl
    obtain ⟨h⟩ := SimplyConnectedSpace.paths_homotopic P1 (P2.trans P0)
    rw [h0, h1, h2, ← classAction_trans, ← Path.map_trans]
    exact congrArg (classAction L e) (_root_.Quotient.sound ⟨h.map σ⟩)

/-- The local system of an official system has that system, up to isomorphism. -/
def systemOfSystem : system (ofSystem L e) ≅ L :=
  NatIso.ofComponents (fun x => (e x).symm.toModuleIso) fun {x y} q => by
    induction q using _root_.Quotient.inductionOn with | _ p => ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    refine (congrArg (fun f : V ≃ₗ[R] V => (e y).symm (f v)) (classAction_congr L e
      (edgeAsPath (pathEdge p)) p fun t => ?_)).trans ((e y).symm_apply_apply _)
    exact congrArg p (stdSimplexHomeomorphUnitInterval.apply_symm_apply t)

end Converse

/-- Different local systems with module `V` have different official systems. -/
theorem system_injective : Function.Injective (system (R := R) (V := V) (X := X)) := by
  intro ℒ ℒ' h
  have hval : ℒ.val = ℒ'.val := funext fun σ => by
    have := (CategoryTheory.Functor.congr_hom h (X := ⟨_⟩) (Y := ⟨_⟩)
      (FundamentalGroupoid.fromPath (.mk (edgeAsPath σ)))).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    rw [← pathEdge_edgeAsPath σ]
    exact LinearEquiv.toLinearMap_injective (congrArg ModuleCat.Hom.hom this)
  rcases ℒ with ⟨v, _⟩
  rcases ℒ' with ⟨v', _⟩
  obtain rfl : v = v' := hval
  rfl

/-- Transport in the system of a local system with module `V` is its transport along the straight
segment. -/
theorem transport_system (ℒ : SpineCalculus.Singular.LocalSystem R V X) {n : ℕ} (σ : C(Splx n, X))
    (p q : Splx n) (a : V) :
    transport (system ℒ) σ p q a = ℒ.segment (convex_splx n) σ p q a := by
  refine congrArg (fun τ => ℒ.val τ a) (ContinuousMap.ext fun t => congrArg σ (Subtype.ext ?_))
  have h : 1 - t.1 1 = t.1 0 := by
    have := t.2.2
    rw [Fin.sum_univ_two] at this
    linarith
  show (1 - t.1 1) • p.1 + t.1 1 • q.1 = ∑ i, t.1 i • (![p, q] i).1
  rw [Fin.sum_univ_two, h]
  rfl

/-- The singular chains with a coefficient in `V` on each simplex are the official singular chains
with coefficients in the system. -/
def singularChainEquiv (ℒ : SpineCalculus.Singular.LocalSystem R V X) (k : ℕ) :
    Chains X V k ≃ₗ[R] Chain (system ℒ) k := by
  classical exact finsuppLequivDFinsupp R

open scoped Classical in
/-- The chain of a single simplex with a coefficient. -/
theorem singularChainEquiv_single (ℒ : SpineCalculus.Singular.LocalSystem R V X) {k : ℕ}
    (σ : C(Splx k, X)) (a : V) :
    singularChainEquiv ℒ k (Finsupp.single σ a) = DFinsupp.single σ a :=
  Finsupp.toDFinsupp_single σ a

/-- **The boundary.**  The boundary of singular chains with coefficients in a local system with
module `V`, `LocalSystem.bdry`, is the official boundary. -/
theorem singularChainEquiv_bdry (ℒ : SpineCalculus.Singular.LocalSystem R V X) (k : ℕ)
    (c : Chains X V (k + 1)) :
    singularChainEquiv ℒ k (ℒ.bdry k c) =
      boundary (system ℒ) k (singularChainEquiv ℒ (k + 1) c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [singularChainEquiv_single, SpineCalculus.Singular.LocalSystem.bdry_single, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (boundary_single _ σ _).symm
    rw [map_zsmul, singularChainEquiv_single]
    refine congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (congrArg (DFinsupp.single (σ.comp (face k i))) ?_)
    rw [← transport_system]
    exact congrArg (fun q => (ℒ.val (pathEdge ((segment _ q).map σ.continuous)) a : V))
      (stdSimplex.map_vertex _ _).symm

/-- **The small chains.**  For every family of subsets of `X`, the chains whose simplices lie in a
member of the family, `chainsIn`, are the official small chains of the family. -/
theorem smallChains_comap_singularChainEquiv (ℒ : SpineCalculus.Singular.LocalSystem R V X)
    (𝒰 : Set (Set X)) (k : ℕ) :
    (smallChains (system ℒ) ((↑) : 𝒰 → Set X) k).comap (singularChainEquiv ℒ k).toLinearMap =
      SpineCalculus.Singular.chainsIn R V 𝒰 k := by
  ext c
  rw [SpineCalculus.Singular.chainsIn, Finsupp.mem_supported]
  refine ⟨fun h σ hσ => ?_, fun h σ hσ => ?_⟩
  · obtain ⟨⟨U, hU⟩, hσU⟩ := h σ (Finsupp.mem_support_iff.1 hσ)
    exact ⟨U, hU, hσU⟩
  · obtain ⟨U, hU, hσU⟩ := h (Finsupp.mem_support_iff.2 hσ)
    exact ⟨⟨U, hU⟩, hσU⟩

end Published2.Links.LocalCoefficients
