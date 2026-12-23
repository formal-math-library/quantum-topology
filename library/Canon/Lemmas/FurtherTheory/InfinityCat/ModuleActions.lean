import Canon.Lemmas.InfinityCat.CommutativeModules.PointedFamily
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# The action of a commutative algebra on a module

The value of a module `M` over `A` at the map `⟨1⟩ ⟶ ⟨2⟩` is the pair of `M` and `A`.  It has two
projections, to `M` and to `A`, and a multiplication to `M`: so an edge to the pair is a scalar and
an element of `M`, both with the same parameters, and has a product.

An edge of modules over `f : A ⟶ B` carries products to products, with the scalars carried along
by `f`.

## Main definitions and results

* `InfinityCat.FurtherTheory.IsComposite`
* `InfinityCat.FurtherTheory.Carries`
* `InfinityCat.FurtherTheory.Carries.of_edge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.FurtherTheory

/-- The edge `c` is a composite of the edges `a` and `b`. -/
def IsComposite {X : SSet.{u}} (a b c : X _⦋1⦌) : Prop :=
  ∃ σ : X _⦋2⦌, X.δ 2 σ = a ∧ X.δ 0 σ = b ∧ X.δ 1 σ = c

namespace IsComposite

variable {X : SSet.{u}} {a b c ab bc abc : X _⦋1⦌}

/-- A composite starts where the first edge does. -/
theorem source_eq (h : IsComposite a b c) : X.δ 1 a = X.δ 1 c := by
  obtain ⟨σ, rfl, -, rfl⟩ := h
  exact δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ

/-- The first edge ends where the second starts. -/
theorem middle_eq (h : IsComposite a b c) : X.δ 0 a = X.δ 1 b := by
  obtain ⟨σ, rfl, rfl, -⟩ := h
  exact δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ

variable [Quasicategory X]

/-- Three triangles with the edges `ab`, `bc` and `(ab)c` give one with the edge `a(bc)`. -/
theorem assoc_right (h : IsComposite a b ab) (h' : IsComposite b c bc)
    (h'' : IsComposite ab c abc) : IsComposite a bc abc := by
  obtain ⟨t₃, rfl, h₃, rfl⟩ := h
  obtain ⟨t₀, h₀, h₀', rfl⟩ := h'
  obtain ⟨t₁, h₁, h₁', rfl⟩ := h''
  obtain ⟨T, T₀, T₁, T₃⟩ := exists_tetrahedron₂ t₀ t₁ t₃ h₁ (h₀.trans h₃.symm)
    (h₀'.trans h₁'.symm)
  refine ⟨X.δ 2 T, ?_, ?_, ?_⟩
  · rw [← T₃]
    exact (δ_comp_δ_apply (i := (2 : Fin 3)) (j := 2) le_rfl T).symm
  · rw [← T₀]
    exact δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) T
  · rw [← T₁]
    exact δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl T

/-- Three triangles with the edges `ab`, `bc` and `a(bc)` give one with the edge `(ab)c`. -/
theorem assoc_left (h : IsComposite a b ab) (h' : IsComposite b c bc)
    (h'' : IsComposite a bc abc) : IsComposite ab c abc := by
  obtain ⟨t₃, rfl, h₃, rfl⟩ := h
  obtain ⟨t₀, h₀, h₀', rfl⟩ := h'
  obtain ⟨t₂, h₂, h₂', rfl⟩ := h''
  obtain ⟨T, T₀, T₂, T₃⟩ := exists_tetrahedron₁ t₀ t₂ t₃ (h₀.trans h₃.symm) h₂'.symm h₂
  refine ⟨X.δ 1 T, ?_, ?_, ?_⟩
  · rw [← T₃]
    exact (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 2) (by decide) T).symm
  · rw [← h₀', ← T₀]
    exact δ_comp_δ_apply (i := (0 : Fin 3)) (j := 0) le_rfl T
  · rw [← T₂]
    exact (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl T).symm

/-- Composites exist. -/
theorem exists_of_eq (a b : X _⦋1⦌) (h : X.δ 0 a = X.δ 1 b) : ∃ c, IsComposite a b c := by
  have := quasicategory₂_truncation (E := X)
  obtain ⟨⟨c, s⟩⟩ := Truncated.Quasicategory₂.fill21 (Edge.mk' a).toTruncated
    (Edge.mk b h.symm rfl).toTruncated
  let t := Edge.CompStruct.ofTruncated (e₀₁ := Edge.mk' a) (e₁₂ := Edge.mk b h.symm rfl)
    (e₀₂ := .ofTruncated c) s
  exact ⟨_, t.simplex, t.d₂, t.d₀, rfl⟩

end IsComposite

/-- Maps carry composites to composites. -/
theorem IsComposite.map {X Y : SSet.{u}} {a b c : X _⦋1⦌} (h : IsComposite a b c) (F : X ⟶ Y) :
    IsComposite (F.app _ a) (F.app _ b) (F.app _ c) := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := h
  exact ⟨F.app _ σ, (δ_naturality_apply _ _ _).symm, (δ_naturality_apply _ _ _).symm,
    (δ_naturality_apply _ _ _).symm⟩

/-- In the nerve of a category composites are those of the category. -/
theorem isComposite_mk₁_iff {D : Type u} [Category* D] {X Y Z : D} {a : (nerve D) _⦋1⦌}
    {g : Y ⟶ Z} {c : X ⟶ Z} :
    IsComposite (X := nerve D) a (ComposableArrows.mk₁ g) (ComposableArrows.mk₁ c) ↔
      ∃ f : X ⟶ Y, a = ComposableArrows.mk₁ f ∧ f ≫ g = c := by
  constructor
  · rintro ⟨σ, rfl, h₀, h₁⟩
    obtain ⟨X', Y', Z', f, g', rfl⟩ := ComposableArrows.mk₂_surjective σ
    rw [nerve.δ₀_mk₂_eq] at h₀
    rw [nerve.δ₁_mk₂_eq] at h₁
    obtain ⟨rfl, rfl, rfl⟩ := (mk₁_eq_mk₁_iff _ _).1 h₀
    obtain ⟨rfl, _, h⟩ := (mk₁_eq_mk₁_iff _ _).1 h₁
    exact ⟨f, nerve.δ₂_mk₂_eq _ _, by simpa using h⟩
  · rintro ⟨f, rfl, rfl⟩
    exact ⟨ComposableArrows.mk₂ f g, nerve.δ₂_mk₂_eq _ _, nerve.δ₀_mk₂_eq _ _,
      nerve.δ₁_mk₂_eq _ _⟩

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- The edge of `C` that a module over `A` has as value at a map `g` of pointed sets with a marked
point. -/
noncomputable def valueEdge (M : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌)
    {x y : MarkedPointed.{u}} (g : x ⟶ y) : C _⦋1⦌ :=
  (M.1.1 : CommutativeModuleSimplex q ⦋0⦌).map.app (op ⦋1⦌)
    ⟨((stdSimplex.{u}.obj ⦋0⦌).σ 0 (stdSimplex.obj₀Equiv.symm 0),
      (nerveMap MarkedPointed.toArrows).app _ (ComposableArrows.mk₁ g)), by
      have h : (M.1.1 : CommutativeModuleSimplex q ⦋0⦌).chain = SSet.const (NFin.pt 1) :=
        yonedaEquiv.injective (((vertex_mem_fibre_iff _ _ _).1 M.2).trans
          (yonedaEquiv_const (NFin.pt 1)).symm)
      exact MarkedPointed.mem_matchedPairs_congr h.symm
        (MarkedPointed.mem_matchedPairs_toArrows _ _)⟩

/-- Two points, the first one marked. -/
def twoPoints : MarkedPointed.{u} :=
  Under.mk (fun _ => some (0 : Fin 2) : FinPtd.of.{u} 1 ⟶ FinPtd.of 2)

/-- Forgetting the point that is not marked. -/
def toModule : twoPoints.{u} ⟶ Under.mk (𝟙 (FinPtd.of.{u} 1)) :=
  Under.homMk (FinPtd.rho.{u} 2 0)
    (funext fun (i : Fin 1) => by obtain rfl := Subsingleton.elim i 0; rfl)

/-- Forgetting the marked point. -/
def toScalar : twoPoints.{u} ⟶ Under.mk (fun _ => none : FinPtd.of.{u} 1 ⟶ FinPtd.of 1) :=
  Under.homMk (FinPtd.rho.{u} 2 1)

/-- Identifying the two points. -/
def multiply : twoPoints.{u} ⟶ Under.mk (𝟙 (FinPtd.of.{u} 1)) :=
  Under.homMk (FinPtd.fold.{u} 2)
    (funext fun (i : Fin 1) => by obtain rfl := Subsingleton.elim i 0; rfl)

/-- In the module `M` over `A` the scalar `a` carries the element `m` to `m'`: all three are
edges with the same source, and an edge to the pair of `M` and `A` has the components `m` and `a`
and the product `m'`. -/
def Carries (M : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌)
    (a m m' : C _⦋1⦌) : Prop :=
  ∃ z : C _⦋1⦌, IsComposite z (valueEdge M toModule) m ∧
    IsComposite z (valueEdge M toScalar) a ∧ IsComposite z (valueEdge M multiply) m'

/-- Along a family of modules the values at the degenerate edges are those of its members. -/
theorem valueEdge_eq {K : SSet.{u}} {φ : K ⟶ commutativeModules q}
    {H : nerve MarkedPointed.{u} ⊗ K ⟶ C} (hH : MarkedPointed.IsFamilyOf φ H) (t : K _⦋0⦌)
    (M : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌)
    (hM : φ.app _ t = M.1.1) {x y : MarkedPointed.{u}} (g : x ⟶ y) :
    H.app (op ⦋1⦌) (ComposableArrows.mk₁ g, K.σ 0 t) = valueEdge M g := by
  have key : ∀ (z : CommutativeModuleSimplex q ⦋0⦌) (_ : φ.app (op ⦋0⦌) t = z)
      (p : (matchedPairs z.chain semiInertArrows.source : SSet.{u}) _⦋1⦌),
      p.1 = ((stdSimplex.{u}.obj ⦋0⦌).σ 0 (stdSimplex.obj₀Equiv.symm 0),
        (nerveMap MarkedPointed.toArrows).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) →
      z.map.app (op ⦋1⦌) p = H.app (op ⦋1⦌) (ComposableArrows.mk₁ g, K.σ 0 t) := by
    rintro _ rfl p hp
    refine (hH _ t _ p ⟨_, MarkedPointed.mem_matchedPairs_toArrows _ _⟩ hp).trans
      (congrArg (H.app _) (Prod.ext ?_ ?_))
    · exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
    · refine (NatTrans.naturality_apply (SSet.yonedaEquiv.symm t)
        (SimplexCategory.σ (n := 0) 0).op _).trans (congrArg (K.σ 0) ?_)
      refine (congrArg ((SSet.yonedaEquiv.symm t).app _) ?_).trans
        (SSet.yonedaEquiv.apply_symm_apply t)
      exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  exact (key _ hM _ rfl).symm

/-- **An edge of modules carries products to products.**  Let `y` be an edge over `f : A ⟶ B` from
the module `N` over `A` to the module `M` over `B`.  If the scalar `a` carries `m` to `m'` in `N`,
then the image of `a` under `f` carries the image of `m` under `y` to that of `m'` in `M`. -/
theorem Carries.of_edge [Quasicategory C] {f : Edge A B}
    {N : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌}
    {M : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) _⦋0⦌}
    {y : (commutativeModules q) _⦋1⦌} (hN : (commutativeModules q).δ 1 y = N.1.1)
    (hM : (commutativeModules q).δ 0 y = M.1.1)
    (hf : (commutativeModules.toAlgebras q).app _ y = f.edge)
    (hp : (commutativeModules.toFinPointed q).app _ y = NFin.{u}.σ 0 (NFin.pt 1))
    {a m m' a₁ m₁ m₁' : C _⦋1⦌} (h : Carries N a m m')
    (ha : IsComposite a ((algebraEval q).app _ (f.edge, NFin.{u}.σ 0 (NFin.pt 1))) a₁)
    (hm : IsComposite m ((commutativeModules.forget q).app _ y) m₁)
    (hm' : IsComposite m' ((commutativeModules.forget q).app _ y) m₁') :
    Carries M a₁ m₁ m₁' := by
  let φ : Δ[1] ⟶ commutativeModules q := SSet.yonedaEquiv.symm y
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  have he : φ.app _ e = y := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hφ : φ ≫ commutativeModules.toFinPointed q = const (NFin.pt 1) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hp]
    exact congrArg (fun g ↦ NFin.{u}.map (Quiver.Hom.op g) (NFin.pt 1))
      (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
  obtain ⟨H, -, hnull, -, hH⟩ := MarkedPointed.exists_toFamily φ hφ
  let P : SSet.{u} := nerve MarkedPointed.{u}
  let θ : P _⦋0⦌ → C _⦋1⦌ := fun v => H.app (op ⦋1⦌) (P.σ 0 v, e)
  have he₁ : φ.app _ ((Δ[1] : SSet.{u}).δ 1 e) = N.1.1 := by
    rw [← hN, ← he]
    exact δ_naturality_apply φ 1 e
  have he₀ : φ.app _ ((Δ[1] : SSet.{u}).δ 0 e) = M.1.1 := by
    rw [← hM, ← he]
    exact δ_naturality_apply φ 0 e
  have end₀ : ∀ {v w : MarkedPointed.{u}} (g : v ⟶ w),
      P.δ 0 (ComposableArrows.mk₁ g) = nerveEquiv.symm w := fun g => ComposableArrows.ext₀ rfl
  have end₁ : ∀ {v w : MarkedPointed.{u}} (g : v ⟶ w),
      P.δ 1 (ComposableArrows.mk₁ g) = nerveEquiv.symm v := fun g => ComposableArrows.ext₀ rfl
  have sq₁ : ∀ {v w : MarkedPointed.{u}} (g : v ⟶ w), IsComposite (valueEdge N g)
      (θ (nerveEquiv.symm w)) (H.app (op ⦋1⦌) (ComposableArrows.mk₁ g, e)) := by
    intro v w g
    rw [← valueEdge_eq hH _ N he₁, ← end₀ g]
    refine IsComposite.map ⟨(P.σ 1 (ComposableArrows.mk₁ g), (Δ[1] : SSet.{u}).σ 0 e),
      Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ H
    · exact δ_comp_σ_succ_apply (S := P) (1 : Fin 2) _
    · exact δ_comp_σ_of_gt_apply (S := Δ[1]) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _
    · exact δ_comp_σ_of_le_apply (S := P) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
    · exact δ_comp_σ_self_apply (S := Δ[1]) (0 : Fin 2) _
    · exact δ_comp_σ_self_apply (S := P) (1 : Fin 2) _
    · exact δ_comp_σ_succ_apply (S := Δ[1]) (0 : Fin 2) _
  have sq₂ : ∀ {v w : MarkedPointed.{u}} (g : v ⟶ w),
      IsComposite (θ (nerveEquiv.symm v)) (valueEdge M g)
        (H.app (op ⦋1⦌) (ComposableArrows.mk₁ g, e)) := by
    intro v w g
    rw [← valueEdge_eq hH _ M he₀, ← end₁ g]
    refine IsComposite.map ⟨(P.σ 0 (ComposableArrows.mk₁ g), (Δ[1] : SSet.{u}).σ 1 e),
      Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ H
    · exact δ_comp_σ_of_gt_apply (S := P) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _
    · exact δ_comp_σ_succ_apply (S := Δ[1]) (1 : Fin 2) _
    · exact δ_comp_σ_self_apply (S := P) (0 : Fin 2) _
    · exact δ_comp_σ_of_le_apply (S := Δ[1]) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
    · exact δ_comp_σ_succ_apply (S := P) (0 : Fin 2) _
    · exact δ_comp_σ_self_apply (S := Δ[1]) (1 : Fin 2) _
  have hbase : θ (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.of.{u} 1)))) =
      (commutativeModules.forget q).app _ y := by
    rw [← he]
    refine Eq.trans ?_ (congrArg (fun ψ => ψ.app (op ⦋1⦌) e) (hH.forget hφ)).symm
    refine congrArg (fun b => H.app (op ⦋1⦌) (b, e)) ?_
    exact congrArg (fun g => P.map (Quiver.Hom.op g) MarkedPointed.base)
      (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
  have hscalar : θ (nerveEquiv.symm (Under.mk (fun _ => none : FinPtd.of.{u} 1 ⟶ FinPtd.of 1))) =
      (algebraEval q).app _ (f.edge, NFin.{u}.σ 0 (NFin.pt 1)) := by
    refine (hnull _ _ e fun i j => rfl).trans (congrArg ((algebraEval q).app _) (Prod.ext ?_ ?_))
    · exact (congrArg ((commutativeModules.toAlgebras q).app _) he).trans hf
    · exact NatTrans.naturality_apply MarkedPointed.target (SimplexCategory.σ (n := 0) 0).op _
  obtain ⟨z, hz, hz', hz''⟩ := h
  obtain ⟨z₁, hz₁⟩ := IsComposite.exists_of_eq z (θ (nerveEquiv.symm twoPoints))
    (hz.middle_eq.trans ((sq₁ toModule).source_eq.trans (sq₂ toModule).source_eq.symm))
  have key : ∀ {w : MarkedPointed.{u}} (g : twoPoints ⟶ w) {c c₁ : C _⦋1⦌},
      IsComposite z (valueEdge N g) c → IsComposite c (θ (nerveEquiv.symm w)) c₁ →
        IsComposite z₁ (valueEdge M g) c₁ := fun g c c₁ hc hc₁ =>
    hz₁.assoc_left (sq₂ g) (hc.assoc_right (sq₁ g) hc₁)
  exact ⟨z₁, key _ hz (hbase ▸ hm), key _ hz' (hscalar ▸ ha), key _ hz'' (hbase ▸ hm')⟩

end InfinityCat.FurtherTheory
