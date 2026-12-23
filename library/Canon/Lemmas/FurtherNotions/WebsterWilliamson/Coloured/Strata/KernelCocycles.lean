import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.KernelGerms
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.UniversalClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.SymmetricClasses

/-!
# Cocycles on the projectors in the kernels of square blocks

The torsion cocycles of classes on the projectors over a chart restrict to the closed subscheme of
the projectors whose images lie in the kernels of square blocks of a web. Near a closed point of the
chart the restrictions are a basis of the cohomology of this subscheme, if the cocycles are a basis
of the cohomology of the projectors in the kernels at the point.

## Main definitions

* `FurtherNotions.WebsterWilliamson.kernelPullback`: the projectors over the charts.
* `FurtherNotions.WebsterWilliamson.kernelCocycle`: the restriction of the cocycle of a class.

## Main results

* `FurtherNotions.WebsterWilliamson.isTorsionBasis_kernelCocycle`
-/

universe w

open CategoryTheory Abelian WebsterWilliamson QuotientStack StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson Charts Matrix MvPolynomial

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth) {v : Chart T F → Chart S F}
  {ε : ∀ q, (chartMap hφ).obj (v q) ⟶ q}
  (hε : ∀ q p, Function.Bijective fun f : p ⟶ v q ↦ (chartMap hφ).map f ≫ ε q)

theorem counit_chartAdjunction (q : Chart T F) : (chartAdjunction hφ ε hε).counit.app q = ε q :=
  (congrArg (· ≫ ε q) ((chartMap @hφ).map_id (v q))).trans (Category.id_comp (ε q))

variable {p q : Chart T F} (f : p ⟶ q)

theorem map_chartPullback_comp :
    (chartMap hφ).map ((chartPullback hφ ε hε).map f) ≫ ε q = ε p ≫ f :=
  (congrArg (_ ≫ ·) (counit_chartAdjunction @hφ hε q)).symm.trans
    (((chartAdjunction @hφ ε hε).counit.naturality f).trans
      (congrArg (· ≫ f) (counit_chartAdjunction @hφ hε p)))

/-- The maps of functions are linear over the functions on the charts of the target. -/
theorem algHom_map_chartPullback {i : q.ring →ₐ[k] (v q).ring} {j : p.ring →ₐ[k] (v p).ring}
    (hi : (ε q).algHom = i) (hj : (ε p).algHom = j) (a : q.ring) :
    ((chartPullback hφ ε hε).map f).algHom (i a) = j (f.algHom a) := by
  subst hi hj
  exact congr($(map_chartPullback_comp @hφ hε f).algHom a)

variable {f} in
/-- The maps of functions preserve the universal points, if the elements of the groups are one. -/
theorem mapPoint_map_chartPullback (hp : (ε p).translation = 1) (hq : (ε q).translation = 1)
    (hf : f.translation = 1) (h : Function.Injective (φ.onGroup (v p).ring)) :
    mapPoint ((chartPullback hφ ε hε).map f).algHom (v q).point = (v p).point := by
  let g : v p ⟶ v q := (chartPullback @hφ ε hε).map f
  have h₁ : mapGroup (S := T) g.algHom 1 * φ.onGroup _ g.translation =
      mapGroup (ε p).algHom 1 * 1 :=
    hq ▸ hf ▸ hp ▸ congrArg Chart.Hom.translation (map_chartPullback_comp @hφ hε f)
  rw [map_one, one_mul] at h₁
  have h₂ : g.translation = 1 :=
    h (h₁.trans ((mul_one _).trans ((map_one _).trans (map_one _).symm)))
  exact g.translation_smul.symm.trans ((congrArg (· • (v p).point) h₂).trans (one_smul _ _))

end WebsterWilliamson.QuotientStack

namespace WebsterWilliamson

variable {N : ℕ} {k : Type} [CommRing k] {A B : Type} [CommRing A] [CommRing B] [Algebra k A]
  [Algebra k B]

theorem Web.map_eq_of_mapPoint_eq {W : Web N} {D : W.Edge → Set (Fin N)} {f : A →ₐ[k] B}
    {x : (W.stack k).Points A} {p : ∀ y, BlockProjector (W.edge y) (D y) A}
    {x' : (W.stack k).Points B} {p' : ∀ y, BlockProjector (W.edge y) (D y) B}
    (h : mapPoint (S := W.projectors D k) f ((x, p) : (W.stack k).Points A × _) =
      ((x', p') : (W.stack k).Points B × _)) (y : W.Edge) : (p y).map f.toRingHom = p' y :=
  congr(($h).2 y)

/-- A homomorphism that respects the universal projectors also respects those whose images lie in
the kernels of square matrices. -/
theorem BlockProjector.map_kernelUniversal {E ι : Type} {m : ι → ℕ} {x : ι → E}
    {col : ∀ t, Fin (m t) ↪ Fin N} {b : E → Fin N → Fin N} {D : E → Set (Fin N)} [Algebra A B]
    {M : ∀ t, Matrix (Fin (m t)) (Fin (m t)) A} {M' : ∀ t, Matrix (Fin (m t)) (Fin (m t)) B}
    {φ : UniversalRing b D A →ₐ[k] UniversalRing b D B}
    (h₁ : ∀ a, φ (algebraMap A _ a) = algebraMap B _ (algebraMap A B a))
    (h₂ : ∀ y, (universal b D A y).map φ.toRingHom = universal b D B y)
    {ψ : KernelRing x col b D M →ₐ[k] KernelRing x col b D M'}
    (hψ : ∀ a, ψ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (φ a)) :
    (∀ a, ψ (algebraMap A _ a) = algebraMap B _ (algebraMap A B a)) ∧
      ∀ y, (kernelUniversal _ _ _ _ M y).map ψ.toRingHom = kernelUniversal _ _ _ _ M' y :=
  ⟨fun a ↦ (hψ _).trans (congrArg (Ideal.Quotient.mk _) (h₁ a)), fun y ↦
    (BlockProjector.ext (Matrix.ext fun _ _ ↦ hψ _)).trans
      (congrArg (map (Ideal.Quotient.mk _)) (h₂ y))⟩

end WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

open BlockProjector Web

instance {N : ℕ} {W : Web N} [Finite W.Edge] : Finite W.edges.Edge := ‹Finite W.Edge›

variable {N : ℕ} {W : Web N} [Finite W.Edge] {ι : Type} {m I : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]

variable (W κ I k F) in
/-- The projectors over the charts. -/
abbrev kernelPullback : Chart (W.stack k) F ⥤ Chart (W.projectors (kernelColumns κ I) k) F :=
  chartPullback (W.isSmooth_ofProjectors (kernelColumns κ I) k) (projectorProjection _)
    bijective_projectorProjection

variable (κ I) in
/-- The functions on the projectors whose images lie in the kernels of square matrices. -/
abbrev CornerRing {A : Type} [CommRing A] (M : ∀ t, Matrix (Fin (m t)) (Fin (m t)) A) : Type :=
  KernelRing (fun t ↦ W.right (κ t).vertex) (fun t ↦ (κ t).col) W.edge (kernelColumns κ I) M

variable (κ I) in
/-- The functions on the projectors over a chart whose images lie in the kernels of the blocks. -/
abbrev ChartRing (r : Chart (W.stack k) F) : Type :=
  ((kernelPullback W I κ k F).obj r).ring ⧸
    (kernelEquations κ I k).ideal ((kernelPullback W I κ k F).obj r).point

variable [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (J : UnitsResolution.{0, 0} k) {d : ℕ}
  (z : TwistClasses F ℓ (W.edges.projectors (kernelColumns (W := W) κ I) k) d) (l : ℕ) (b : ℤ)
  (n : ℕ)

/-- The torsion cocycle of a class on the projectors, restricted to those whose images lie in the
kernels of the square blocks. -/
def kernelCocycle (r : Chart (W.projectors (kernelColumns κ I) k) F) :
    J.obj n (r.ring ⧸ (kernelEquations κ I k).ideal r.point) :=
  J.map n (Ideal.Quotient.mkₐ k _) (J.map n ((lift F r.point.2).restrictScalars k)
    (universalCocycle J z l b n))

variable {J l b n}

theorem map_kernelCocycle {r : Chart (W.projectors (kernelColumns κ I) k) F} {R : Type} [CommRing R]
    [Algebra k R] [Algebra F R] [IsScalarTower k F R]
    (f : r.ring ⧸ (kernelEquations κ I k).ideal r.point →ₐ[F] R)
    {p : ∀ y, BlockProjector (W.edge y) (kernelColumns κ I y) R}
    (hp : ∀ y, (r.point.2 y).map (f.comp (Ideal.Quotient.mkₐ F _)).toRingHom = p y) :
    J.map n (f.restrictScalars k) (kernelCocycle J z l b n r) =
      J.map n ((lift F p).restrictScalars k) (universalCocycle J z l b n) := by
  refine (J.map_comp ..).symm.trans ((J.map_comp ..).symm.trans ?_)
  rw [← comp_lift hp]
  rfl

variable {Λ : Type*} {d : Λ → ℕ}
  {z : ∀ i, TwistClasses F ℓ (W.edges.projectors (kernelColumns (W := W) κ I) k) (d i)}

/-- The charts of the closed substack have the functions of `CornerRing`. This identifies the
cocycles, also over étale algebras. -/
theorem exists_algEquiv_cornerRing {c : Λ → J.obj n (UniversalRing W.edge (kernelColumns κ I) F)}
    (hc : (fun i ↦ universalCocycle J (z i) l b n) = c) (q : Chart (W.stack k) F)
    {M : ∀ t, Matrix (Fin (m t)) (Fin (m t)) q.ring}
    (hM : (fun t ↦ matrixStack.points _ (((κ t).map k).onPoints q.point)) = M) :
    ∃ e : ChartRing I κ q ≃ₐ[F] CornerRing I κ M, (∀ i, J.map n (e.toAlgHom.restrictScalars k)
        (kernelCocycle J (z i) l b n ((kernelPullback W I κ k F).obj q)) =
      J.map n ((lift F (kernelUniversal _ _ _ _ M)).restrictScalars k) (c i)) ∧
    ∀ (B : Type) [CommRing B] [Algebra q.ring B] [Algebra.Etale q.ring B],
      ∃ (_ : Algebra k B) (_ : Algebra F B) (_ : IsScalarTower k F B) (_ : IsScalarTower F q.ring B)
        (ψ : CornerRing I κ M →ₐ[k] CornerRing I κ fun t ↦ (M t).map (algebraMap q.ring B))
        (e' : ChartRing I κ (q.ofEtale B) ≃ₐ[F]
          CornerRing I κ fun t ↦ (M t).map (algebraMap q.ring B)),
        ((∀ a, ψ (algebraMap q.ring _ a) = algebraMap B _ (algebraMap q.ring B a)) ∧
          ∀ y, (kernelUniversal _ _ _ _ M y).map ψ.toRingHom = kernelUniversal _ _ _ _ _ y) ∧
        (∀ i, J.map n (e'.toAlgHom.restrictScalars k)
            (kernelCocycle J (z i) l b n ((kernelPullback W I κ k F).obj (q.ofEtale B))) =
          J.map n ((lift F (kernelUniversal _ _ _ _ _)).restrictScalars k) (c i)) ∧
        ∀ a, ψ (e a) = e' ((kernelEquations κ I k).closedAlgHom
          ((kernelPullback W I κ k F).map (q.ofEtaleMap B)) a) := by
  subst hM hc
  refine ⟨AlgEquiv.refl, fun i ↦ map_kernelCocycle (z i) _ fun _ ↦ rfl, fun B _ _ _ ↦ ?_⟩
  let : Algebra k B := .compHom B (algebraMap k q.ring)
  let : Algebra F B := .compHom B (algebraMap F q.ring)
  have : IsScalarTower k F B := .of_algebraMap_eq fun c ↦
    congrArg (algebraMap q.ring B) (IsScalarTower.algebraMap_apply k F q.ring c)
  let g := (kernelPullback W I κ k F).map (q.ofEtaleMap B)
  refine ⟨_, inferInstance, inferInstance, .of_algebraMap_eq fun _ ↦ rfl,
    (kernelEquations κ I k).closedAlgHom g, AlgEquiv.refl,
    map_kernelUniversal (φ := g.algHom) ?_ ?_ fun _ ↦ rfl,
    fun i ↦ map_kernelCocycle (z i) _ fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact algHom_map_chartPullback (W.isSmooth_ofProjectors (kernelColumns κ I) k)
      bijective_projectorProjection (q.ofEtaleMap B)
      (i := IsScalarTower.toAlgHom k q.ring (UniversalRing W.edge (kernelColumns κ I) q.ring))
      (j := IsScalarTower.toAlgHom k B (UniversalRing W.edge (kernelColumns κ I) B)) rfl rfl
  · exact map_eq_of_mapPoint_eq (mapPoint_map_chartPullback
      (W.isSmooth_ofProjectors (kernelColumns κ I) k) bijective_projectorProjection rfl rfl rfl
      Function.injective_id)

/-- Near a closed point, the cohomology of the projectors whose images lie in the kernels of the
square blocks has the basis of the cohomology of the projectors in the kernels at the point. -/
theorem isTorsionBasis_kernelCocycle [Finite ι]
    (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
    (he : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
      W.edge (W.right (κ t).vertex) ((κ t).col j))
    {q : Chart (W.stack k) F} (hq : q.level = l) {Q : PrimeSpectrum q.ring} (hQ : IsClosed {Q})
    {r s : ι → ℕ} {e : ∀ t, Fin (m t) ≃ Fin (r t) ⊕ Fin (s t)} (hI : ∀ t, I t ≤ s t)
    {σ : Type} [Finite σ] {θ : MvPolynomial (σ ⊕ Σ t, Fin (s t) × Fin (s t)) F →ₐ[F] q.ring}
    (hθ : θ.toRingHom.Etale) (hθQ : ∀ i, θ (X (.inr i)) ∈ Q.asIdeal)
    (hM : ∀ t, ∃ U V : GL (Fin (m t)) q.ring,
      matrixStack.points _ (((κ t).map k).onPoints q.point) =
        U.1 * (fromBlocks 1 0 0 (.of fun i j ↦ θ (X (.inr ⟨t, i, j⟩)))).submatrix (e t) (e t) * V.1)
    {f' : UniversalRing W.edge (kernelColumns κ I) F →ₐ[F]
      UniversalRing (fun y ↦ refinedBlocks (W.edge y) (kernelColumns κ s y)) (kernelColumns κ I) F}
    (hf' : ∀ y, ((universal W.edge (kernelColumns κ I) F y).map f'.toRingHom).matrix =
      (universal (fun y ↦ refinedBlocks (W.edge y) (kernelColumns κ s y)) (kernelColumns κ I) F
        y).matrix) {T : Finset Λ}
    (hT : J.IsTorsionBasis (ℓ ^ l) n
      (fun i ↦ J.map n (f'.restrictScalars k) (universalCocycle J (z i) l b n)) T) :
    (∀ y, ℓ ^ l • y = 0 → J.d n _ y = 0 →
      ∃ (r : Chart (W.stack k) F) (g : r ⟶ q), Chart.IsEtale g ∧
        Q ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧ ∃ a : Λ → ℤ,
          J.IsTorsionBoundary (ℓ ^ l) n
            (J.map n ((kernelEquations κ I k).closedAlgHom ((kernelPullback W I κ k F).map g)) y -
              ∑ i ∈ T, a i • kernelCocycle J (z i) l b n ((kernelPullback W I κ k F).obj r))) ∧
    ∀ a : Λ → ℤ, J.IsTorsionBoundary (ℓ ^ l) n
        (∑ i ∈ T, a i • kernelCocycle J (z i) l b n ((kernelPullback W I κ k F).obj q)) →
      ∀ i ∈ T, ((ℓ ^ l : ℕ) : ℤ) ∣ a i := by
  choose U V hM using hM
  have : NeZero (ℓ : F) := .nat_of_injective (algebraMap k F).injective
  have hn : ((ℓ ^ l : ℕ) : F) ≠ 0 := by simpa using fun h ↦ absurd h (NeZero.ne (ℓ : F))
  -- the cocycles and the matrices, without their definitions
  obtain ⟨c, hc⟩ : ∃ c : Λ → J.obj n (UniversalRing W.edge (kernelColumns κ I) F),
    (fun i ↦ universalCocycle J (z i) l b n) = c := ⟨_, rfl⟩
  obtain ⟨M, hM'⟩ : ∃ M, (fun t ↦ matrixStack.points _ (((κ t).map k).onPoints q.point)) = M :=
    ⟨_, rfl⟩
  have hc₁ (i) : ℓ ^ l • c i = 0 ∧ J.d n _ (c i) = 0 :=
    hc ▸ universalCocycle_smul_eq_zero J (z i) l b n
  have hB := isTorsionBasis_germ J hn (x := fun t ↦ W.right (κ t).vertex)
    (col := fun t ↦ (κ t).col) (b := W.edge) hκ
    (fun t i j ↦ ⟨(κ t).exists_col i j, by rintro ⟨j, rfl⟩; exact he t i j⟩) hI θ hθ Q hQ hθQ
    (fun t ↦ (congrFun hM' t).symm.trans (hM t)) (D := kernelColumns κ I) (D' := kernelColumns κ s)
    rfl rfl T c (fun i ↦ (hc₁ i).1) (fun i ↦ (hc₁ i).2) (fun g i ↦ by
      subst hc
      exact isTorsionBoundary_universalCocycle_sub (W := W) (V := W.edges) (f := W.toEdges)
        (D := kernelColumns (W := W) κ I) (D' := kernelColumns κ I) (z i) (fun _ ↦ rfl)
        (r := (kernelPullback W I κ k F).obj q) ((W.edges.group _).symm fun y ↦
          blockSubgroup.map (W.edge y) (algebraMap q.ring (UniversalRing W.edge _ q.ring)) (g y)) 1
        (fun _ ↦ rfl) (fun _ ↦ one_smul _ _) hq) f' hf' (hc ▸ hT)
  obtain ⟨e₁, he₁, h⟩ := exists_algEquiv_cornerRing hc q hM'
  refine ⟨fun y hy hy' ↦ ?_, fun a ha ↦ hB.2 a ?_⟩
  · obtain ⟨B, _, _, _, hB₁, hB₂⟩ := hB.1 (J.map n (e₁.toAlgHom.restrictScalars k) y)
      (by rw [← map_nsmul, hy, map_zero]) (by rw [J.d_map, hy', map_zero])
    obtain ⟨_, _, _, _, ψ, e₂, hψ, he₂, he₂'⟩ := h B
    obtain ⟨a, ha⟩ := hB₂ ψ hψ.1 hψ.2
    refine ⟨q.ofEtale B, q.ofEtaleMap B, q.isEtale_ofEtaleMap B, hB₁, a, ?_⟩
    have h₁ (x) : J.map n (e₂.symm.toAlgHom.restrictScalars k)
        (J.map n (e₂.toAlgHom.restrictScalars k) x) = x := by
      rw [← J.map_comp]
      exact (congrArg (J.map n · x) (AlgHom.ext e₂.symm_apply_apply)).trans (J.map_id ..)
    have h₂ : J.map n ψ (J.map n (e₁.toAlgHom.restrictScalars k) y) =
        J.map n (e₂.toAlgHom.restrictScalars k) (J.map n ((kernelEquations κ I k).closedAlgHom
          ((kernelPullback W I κ k F).map (q.ofEtaleMap B))) y) := by
      rw [← J.map_comp, ← J.map_comp]
      exact congrArg (J.map n · y) (AlgHom.ext he₂')
    have h := ha.map (e₂.symm.toAlgHom.restrictScalars k)
    simpa only [h₂, map_sub, map_sum, map_zsmul, ← he₂, h₁] using h
  · have h := ha.map (e₁.toAlgHom.restrictScalars k)
    simpa only [map_sum, map_zsmul, he₁] using h

end FurtherNotions.WebsterWilliamson
