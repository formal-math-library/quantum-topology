import Canon.ClassicalLanglands.AssociatedDeRham
import Canon.ClassicalLanglands.BunDeterminant
import Canon.Lemmas.AlgebraicGeometry.PullbackComparison
import Canon.Lemmas.CategoryTheory.CompHEq
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PointEval
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.PointCurve
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant

/-!
# The centre of the group on determinants of cohomology

A central rational point `g` of `G` is an automorphism of every family `P` of `G`-bundles. If `g`
acts on the representation `V` as the scalar `c`, this automorphism acts on the line `D(V_P ⊗ L)`
as the power of `c` to the Euler characteristic of `V_P ⊗ L`, up to the sign of the exponent, since
the maps of a module on `Bun_G` are inverse images.

## Main definitions

* `FurtherNotions.BunCentre.centralMap`: the automorphism of a family by a central rational point.

## Main results

* `FurtherNotions.BunCentre.eq_map_translated`: an equivariant function is `g` times its translate.
* `FurtherNotions.BunCentre.value_map_centralMap`: the action on `D(V_P ⊗ L)`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TopologicalSpace WithConv TensorProduct ClassicalLanglands

namespace FurtherNotions.BunCentre

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Sections

variable {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π) (g : WithConv (H →ₐ[k] k))

/-- The graph of a constant map to the group. -/
def graph : P ⟶ pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
  pullback.lift (𝟙 P) ((π ≫ f) ≫ Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)) (by
    rw [Category.id_comp, Category.assoc, ← Spec.map_comp]
    have h : CommRingCat.ofHom (algebraMap k H) ≫ CommRingCat.ofHom g.ofConv.toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (g.ofConv.comp_algebraMap)
    rw [h, Spec.map_id, Category.comp_id])

/-- The first component of the graph is the identity of `P`. -/
theorem graph_fst : graph f π g ≫ pullback.fst _ _ = 𝟙 P :=
  pullback.lift_fst _ _ _

/-- The second component of the graph is the constant map with the value `g`. -/
theorem graph_snd : graph f π g ≫ pullback.snd _ _ =
    (π ≫ f) ≫ Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) :=
  pullback.lift_snd _ _ _

/-- The graph sends the part of `P` over `U` into the part of `P × G` over `U`. -/
theorem preimage_le_graph (U : Y.Opens) :
    π ⁻¹ᵁ U ≤ graph f π g ⁻¹ᵁ (pullback.fst (π ≫ f) (Spec.map (CommRingCat.ofHom
      (algebraMap k H))) ⁻¹ᵁ (π ⁻¹ᵁ U)) := by
  rw [← Scheme.Hom.comp_preimage (graph f π g), graph_fst]
  exact le_rfl

/-- Functions on `P × G` restricted to the graph of a constant map. -/
def onGraph (U : Y.Opens) : productSections (H := H) f π U →ₐ[k] totalSections f π U :=
  overMap (graph f π g) (by rw [← Category.assoc, graph_fst, Category.id_comp])
    (preimage_le_graph f π g U)

/-- A function on `P`, taken as a function on `P × G` and restricted to the graph, is the same
function. -/
theorem onGraph_projMap (U : Y.Opens) (a : totalSections f π U) :
    onGraph f π g U (projMap f π U a) = a :=
  (overMap_comp _ _ _ _ _ _ a).trans
    ((overMap_congr (graph_fst f π g) _ (Category.id_comp _) _ le_rfl a).trans (overMap_id a))

/-- A function `b` on the group, taken as a function on `P × G` and restricted to the graph, is the
constant `b(g)`. -/
theorem onGraph_groupMap (U : Y.Opens) (b : H) :
    onGraph f π g U (groupMap f π U b) = algebraMap k _ (g.ofConv b) := by
  have h : Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k H)) =
        Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext g.ofConv.comp_algebraMap)
  have hk : (π ≫ f) ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) = π ≫ f := by
    rw [show CommRingCat.ofHom (algebraMap k k) = 𝟙 _ from rfl, Spec.map_id, Category.comp_id]
  refine Eq.trans (overMap_comp (pullback.snd (π ≫ f) (Spec.map (CommRingCat.ofHom
    (algebraMap k H)))) pullback.condition.symm (graph f π g)
      (by rw [← Category.assoc, graph_fst, Category.id_comp]) le_top (preimage_le_graph f π g U)
      (toSpecSections H b)) ?_
  refine (overMap_congr (graph_snd f π g) _ (by rw [Category.assoc, h, hk]) _ le_top _).trans ?_
  refine (overMap_comp (Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)) h (π ≫ f) hk le_rfl le_top
    (toSpecSections H b)).symm.trans ?_
  refine (congrArg (overMap (W := ⊤) (W' := π ⁻¹ᵁ U) (π ≫ f) hk le_top)
    ((toSpecSections_map g.ofConv h b).trans
      ((toSpecSections (k := k) k).commutes (g.ofConv b)))).trans ?_
  exact (overMap (W := ⊤) (W' := π ⁻¹ᵁ U) (π ≫ f) hk le_top).commutes (g.ofConv b)

/-- Right translation by a rational point. -/
def translation : P ⟶ P :=
  graph f π g ≫ α

include hα in
/-- Right translation by `g` commutes with the projection of `P` to `Y`. -/
theorem translation_comp : translation f π α g ≫ π = π := by
  rw [translation, Category.assoc, hα, ← Category.assoc, graph_fst, Category.id_comp]

include hα in
/-- Right translation by `g` sends the part of `P` over `U` into itself. -/
theorem preimage_le_translation (U : Y.Opens) : π ⁻¹ᵁ U ≤ translation f π α g ⁻¹ᵁ (π ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, translation_comp f π α hα g]

/-- Inverse image of functions under right translation. -/
def translated (U : Y.Opens) : totalSections f π U →ₐ[k] totalSections f π U :=
  overMap (translation f π α g) (by rw [← Category.assoc, translation_comp f π α hα g])
    (preimage_le_translation f π α hα g U)

/-- The inverse image of a function along the action, restricted to the graph, is its inverse image
under right translation by `g`. -/
theorem onGraph_actMap (U : Y.Opens) (a : totalSections f π U) :
    onGraph f π g U (actMap f π α hα U a) = translated f π α hα g U a :=
  (overMap_comp _ _ _ _ _ _ a).trans (overMap_congr rfl _ _ _ _ a)

variable (V : FDComod.{u, u} k H)

/-- A function on `P` with values in `V`, taken as one on `P × G` and restricted to the graph, is
the same function. -/
theorem onGraph_constTwist (U : Y.Opens) (z : totalSections f π U ⊗[k] V) :
    (onGraph f π g U).toLinearMap.rTensor V (constTwist f π V U z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [constTwist, onGraph_projMap]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Restriction to the graph takes the product of a function with a function with values in `V` to
the product of the restrictions. -/
theorem onGraph_smul (U : Y.Opens) (c : productSections (H := H) f π U)
    (z : productSections (H := H) f π U ⊗[k] V) :
    (onGraph f π g U).toLinearMap.rTensor V (c • z) =
      onGraph f π g U c • (onGraph f π g U).toLinearMap.rTensor V z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [TensorProduct.smul_tmul']
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]

/-- The coaction on a vector `v`, taken as a function on `P × G` and restricted to the graph, is the
constant `g v`. -/
theorem onGraph_evalCoact (U : Y.Opens) (v : V) :
    (onGraph f π g U).toLinearMap.rTensor V (evalCoact f π V U v) = 1 ⊗ₜ pointOp V g v := by
  have : ∀ z : V ⊗[k] H, (onGraph f π g U).toLinearMap.rTensor V (TensorProduct.comm k V _
      ((groupMap f π U).toLinearMap.lTensor V z)) =
        1 ⊗ₜ TensorProduct.rid k V (g.ofConv.toLinearMap.lTensor V z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul w b => simp [onGraph_groupMap, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    | add a b ha hb => simp only [map_add, ha, hb, TensorProduct.tmul_add]
  exact this (V.coact v)

/-- The inverse image of a function with values in `V` along the action, twisted by the coaction and
restricted to the graph, is `g` times its inverse image under right translation by `g`. -/
theorem onGraph_actTwist (U : Y.Opens) (z : totalSections f π U ⊗[k] V) :
    (onGraph f π g U).toLinearMap.rTensor V (actTwist f π α hα V U z) =
      TensorProduct.map (translated f π α hα g U).toLinearMap (pointOp V g) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    rw [actTwist_tmul, onGraph_smul, onGraph_evalCoact, onGraph_actMap]
    simp [TensorProduct.smul_tmul']
  | add a b ha hb => simp only [map_add, ha, hb]

/-- An equivariant function is `g` times its inverse image under right translation by `g`. -/
theorem eq_map_translated {U : Y.Opens} (s : equivariantSections f π α hα V U) :
    TensorProduct.map (translated f π α hα g U).toLinearMap (pointOp V g) s.1 = s.1 :=
  (onGraph_actTwist f π α hα g V U s.1).symm.trans ((congrArg _ s.2).symm.trans
    (onGraph_constTwist f π g V U s.1))

end Sections

section Determinant

open DetCohomology Matrix

variable {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {E : (Total f S).Modules} {V : S.left.affineOpens}

/-- The `i`-th column of the scalar matrix `r` combines the cochains `e` of degree zero to `r` times
the `i`-th one. -/
theorem combination₀_scalar {n : ℕ} (e : Fin n → Cochain₀ E V.1) (r : Γ(S.left, V.1)) (i : Fin n) :
    combination₀ e (fun j => (r • (1 : Matrix (Fin n) (Fin n) Γ(S.left, V.1))) j i) = r • e i := by
  rw [combination₀_eq, ← ofColumns_single (R := Γ(S.left, V.1)) e i, ← map_smul]
  congr 1
  funext j
  simp [Pi.single_apply, one_apply, eq_comm]

/-- The `i`-th column of the scalar matrix `r` combines the cochains `e` of degree one to `r` times
the `i`-th one. -/
theorem combination₁_scalar {n : ℕ} (e : Fin n → Cochain₁ E V.1) (r : Γ(S.left, V.1)) (i : Fin n) :
    combination₁ e (fun j => (r • (1 : Matrix (Fin n) (Fin n) Γ(S.left, V.1))) j i) = r • e i := by
  rw [combination₁_eq, ← ofColumns_single (R := Γ(S.left, V.1)) e i, ← map_smul]
  congr 1
  funext j
  simp [Pi.single_apply, one_apply, eq_comm]

/-- The determinant of a scalar on a complex of free modules. -/
theorem isTwoTermDet_scalar {R : Type*} [CommRing R] {n₀ n₁ : ℕ} (d : Matrix (Fin n₁) (Fin n₀) R)
    {r r' : R} (hr : r * r' = 1) :
    IsTwoTermDet d d (r • (1 : Matrix (Fin n₀) (Fin n₀) R)) (r • (1 : Matrix (Fin n₁) (Fin n₁) R))
      (r ^ n₀ * r' ^ n₁) := by
  have hu : IsUnit r := IsUnit.of_mul_eq_one r' hr
  have hu' : IsUnit r' := IsUnit.of_mul_eq_one r ((mul_comm r' r).trans hr)
  refine ⟨by simp, rfl, 0, r' • 1, ?_, (hu.pow _).mul (hu'.pow _), ?_⟩
  · rw [smul_mul_smul_comm, hr, Matrix.mul_one, one_smul, Matrix.mul_zero, sub_zero]
  · rw [(Nat.even_mul_succ_self n₁).neg_one_pow, _root_.one_mul, coneBlock,
      show (finSumFinEquiv.symm ∘ Fin.cast rfl : Fin (n₀ + n₁) → Fin n₀ ⊕ Fin n₁) =
        finSumFinEquiv.symm from rfl, det_submatrix_equiv_self, det_fromBlocks_zero₁₂]
    simp

/-- An automorphism that is multiplication by `r` over the preimage of `V` multiplies the value at
a resolution of ranks `n₀`, `n₁` by `r ^ n₀ / r ^ n₁`. -/
theorem value_detCohomologyMap_of_act (e : E ≅ E) {U : S.left.Opens}
    (ω : Γ(detCohomology f S E, U)) (hV : V.1 ≤ U) (a : Resolution E V) {r r' : Γ(S.left, V.1)}
    (hr : r * r' = 1)
    (he : ∀ (A : X.Opens) (m : Γ(E, box f S A V.1)), e.inv.app (box f S A V.1) m = act r' m) :
    value ((detCohomologyMap e).app U ω) V hV a = r ^ a.rank₀ * r' ^ a.rank₁ * value ω V hV a := by
  have hact : ∀ (A : X.Opens) (m : Γ(E, box f S A V.1)), r • e.inv.app (box f S A V.1) m = m :=
    fun A m => by rw [he, act_eq_smul, ← mul_smul, hr, one_smul]
  refine (show sections E U from ω).2.2 V hV a (a.map e.symm) _
    ⟨(r • 1 : Matrix (Fin a.rank₀) (Fin a.rank₀) Γ(S.left, V.1)),
      (r • 1 : Matrix (Fin a.rank₁) (Fin a.rank₁) Γ(S.left, V.1)), 0,
      ⟨(isTwoTermDet_scalar a.d hr).1, fun i => ?_, fun i => ?_⟩, isTwoTermDet_scalar a.d hr⟩
  · refine (combination₀_scalar _ r i).trans (funext fun A => ?_)
    refine (hact A (a.gen₀ i A)).trans ?_
    simp [combination₀, act]
  · refine (combination₁_scalar _ r i).trans (funext fun A => funext fun B => ?_)
    refine (hact _ (a.gen₁ i A B)).trans ?_
    simp [differential]

/-- The action on determinants of a map followed by an isomorphism. -/
theorem detCohomologyHom_comp {E' E'' : (Total f S).Modules} (ψ : E ⟶ E') (e : E' ≅ E'') :
    detCohomologyHom (ψ ≫ e.hom) = detCohomologyHom ψ ≫ detCohomologyMap e := by
  by_cases h : IsIso ψ
  · rw [detCohomologyHom_of_isIso ψ, detCohomologyHom_of_isIso]
    refine Eq.trans ?_ (detCohomologyMap_comp_map (asIso ψ) e).symm
    exact congrArg detCohomologyMap (Iso.ext rfl)
  · have h' : ¬ IsIso (ψ ≫ e.hom) := fun hc => h (IsIso.of_isIso_comp_right ψ e.hom)
    rw [detCohomologyHom, dif_neg h', detCohomologyHom, dif_neg h, zero_comp]

end Determinant

section Families

variable {C : Over (Spec (CommRingCat.of k))}

/-- A rational point of the group as a constant map. -/
def constant (g : WithConv (H →ₐ[k] k)) (T : Over (Spec (CommRingCat.of k))) :
    T ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)) :=
  Over.homMk (T.hom ≫ Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)) (by
    have h : CommRingCat.ofHom (algebraMap k H) ≫ CommRingCat.ofHom g.ofConv.toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (g.ofConv.comp_algebraMap)
    show (T.hom ≫ _) ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) = T.hom
    rw [Category.assoc, ← Spec.map_comp, h, Spec.map_id, Category.comp_id])

/-- A map followed by the constant map with the value `g` is the constant map with the value `g`. -/
theorem comp_constant (g : WithConv (H →ₐ[k] k)) {T T' : Over (Spec (CommRingCat.of k))}
    (x : T' ⟶ T) : x ≫ constant g T = constant g T' := by
  ext1
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w x))

variable (H) in
/-- A rational point commutes with all points of the group. -/
def IsCentral (g : WithConv (H →ₐ[k] k)) : Prop :=
  ∀ (T : Over (Spec (CommRingCat.of k)))
    (x : T ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))),
    x * constant g T = constant g T * x

/-- In a commutative group all points are central. -/
theorem isCentral_of_isCommMonObj
    [IsCommMonObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))]
    (g : WithConv (H →ₐ[k] k)) : IsCentral H g :=
  fun T x => mul_comm x (constant g T)

/-- Translation of a torsor by a central rational point commutes with the action of the group. -/
theorem act_constant {g : WithConv (H →ₐ[k] k)} (hg : IsCentral H g) {Y : Over (Spec (.of k))}
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y) :
    P.act ≫ lift (𝟙 _) (constant g _) ≫ P.act =
      lift (fst _ _ ≫ lift (𝟙 _) (constant g _) ≫ P.act) (snd _ _) ≫ P.act := by
  have h₁ := P.action.act_mul (fst P.tot _) (snd P.tot _) (constant g _)
  have h₂ := P.action.act_mul (fst P.tot _) (constant g _) (snd P.tot _)
  rw [hg, h₂, lift_fst_snd, Category.id_comp] at h₁
  simp only [comp_lift_assoc, Category.comp_id, comp_constant]
  exact h₁.symm

/-- Acting by a constant map is right translation. -/
theorem lift_constant_act_left (g : WithConv (H →ₐ[k] k)) {Y : Over (Spec (.of k))}
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y) :
    (lift (𝟙 _) (constant g _) ≫ P.act).left =
      translation Y.hom P.proj.left P.schemeAct g := by
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (Over.comp_left _ _ _ _ _).trans (congrArg (· ≫ P.act.left) ?_)
  refine (Over.lift_left _ _).trans ?_
  apply pullback.hom_ext
  · refine (pullback.lift_fst _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [pullback.congrHom_hom]
    refine Eq.trans ?_ (congrArg _ (pullback.lift_fst _ _ _).symm)
    refine Eq.trans ?_ (congrArg _ (Category.comp_id _).symm)
    exact (graph_fst _ _ _).symm
  · refine (pullback.lift_snd _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [pullback.congrHom_hom]
    refine Eq.trans ?_ (congrArg _ (pullback.lift_snd _ _ _).symm)
    refine Eq.trans ?_ (congrArg _ (Category.comp_id _).symm)
    refine Eq.trans ?_ (graph_snd _ _ _).symm
    exact congrArg (· ≫ _) (Over.w P.proj).symm

/-- The automorphism of a family by a central rational point. -/
def centralMap {g : WithConv (H →ₐ[k] k)} (hg : IsCentral H g)
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) : P ⟶ P where
  base := 𝟙 _
  map :=
    { hom := lift (𝟙 _) (constant g _) ≫ P.torsor.act
      isPullback := SchemeTorsor.isPullback_of_equivariant _
        (by rw [Category.assoc, P.torsor.act_proj, lift_fst_assoc, Category.id_comp,
          MonoidalCategory.whiskerLeft_id, Category.comp_id]) (act_constant hg P.torsor)
      act_hom := act_constant hg P.torsor }

/-- A constant as a function on an open. -/
def constantFunction (T : Over (Spec (CommRingCat.of k))) (U : T.left.Opens) : k →+* Γ(T.left, U) :=
  algebraMap k (overSections T.hom U)

variable {g : WithConv (H →ₐ[k] k)} (hg : IsCentral H g) {V : FDComod.{u, u} k H} {c : k}
  (hV : pointOp V g = c • LinearMap.id)

/-- The restriction of a constant function to an open is the constant function on this open. -/
theorem res_constantFunction (T : Over (Spec (CommRingCat.of k))) (c : k) (U : T.left.Opens) :
    T.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (constantFunction T ⊤ c) =
      constantFunction T U c :=
  (overMap_res (z := T.hom) (le_top : U ≤ ⊤) _).symm.trans
    ((overMap (𝟙 T.left) (Category.id_comp T.hom) (W := ⊤) (W' := U) le_top).commutes c)

/-- A constant function acts on functions on a torsor as the scalar. -/
theorem constantFunction_smul {Y : Over (Spec (CommRingCat.of k))} {P : Scheme.{u}}
    (π : P ⟶ Y.left) (c : k) (U : Y.left.Opens) (z : totalSections Y.hom π U ⊗[k] V) :
    (show Γ(Y.left, U) from Y.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (constantFunction Y ⊤ c)) • z = c • z := by
  have h : (π.app U).hom (Y.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (constantFunction Y ⊤ c)) = algebraMap k (totalSections Y.hom π U) c := by
    rw [res_constantFunction, Scheme.Hom.app_eq_appLE]
    exact (overMap (z := Y.hom) (W := U) (W' := π ⁻¹ᵁ U) π rfl le_rfl).commutes c
  refine (smul_total Y.hom π V U _ z).trans ?_
  refine (congrArg (fun a : totalSections Y.hom π U => a • z) h).trans ?_
  exact algebraMap_smul _ c z

include hV in
/-- On equivariant functions the inverse image along a translation by `g`, times `c`, is the inverse
image along the identity. -/
theorem smul_totalPullback {Y Y₁ P : Scheme.{u}} {f : Y ⟶ Spec (.of k)} {f₁ : Y₁ ⟶ Spec (.of k)}
    {π : P ⟶ Y} {π₁ : P ⟶ Y₁}
    {α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P}
    (hα : α ≫ π = pullback.fst _ _ ≫ π) (t : Y₁ ⟶ Y) (ht : t ≫ f = f₁) {q q₁ : P ⟶ P}
    (hq : q ≫ π = π₁ ≫ t) (hq₁ : q₁ ≫ π = π₁ ≫ t) (h : q = translation f π α g) (h₁ : q₁ = 𝟙 P)
    {U : Y.Opens} (s : equivariantSections f π α hα V U) :
    c • (totalPullback f f₁ π π₁ t ht q hq U).toLinearMap.rTensor V s.1 =
      (totalPullback f f₁ π π₁ t ht q₁ hq₁ U).toLinearMap.rTensor V s.1 := by
  have e : ∀ z : totalSections f π U ⊗[k] V,
      c • (totalPullback f f₁ π π₁ t ht q hq U).toLinearMap.rTensor V z =
        (totalPullback f f₁ π π₁ t ht q₁ hq₁ U).toLinearMap.rTensor V
          (TensorProduct.map (translated f π α hα g U).toLinearMap (pointOp V g) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      have ha : totalPullback f f₁ π π₁ t ht q₁ hq₁ U (translated f π α hα g U a) =
          totalPullback f f₁ π π₁ t ht q hq U a :=
        (overMap_comp _ _ _ _ _ _ a).trans
          (overMap_congr (by rw [h₁, Category.id_comp, h]) _ _ _ _ a)
      simp [hV, ha]
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  rw [e, eq_map_translated]

include hV in
/-- The comparison of bundles along a central automorphism, times `c`, is that of the identity. -/
theorem bundleComparison_centralMap
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    SchemeTorsor.bundleComparison (centralMap hg P).map V ≫
        (Scheme.Modules.pushforward (C ◁ 𝟙 P.base).left).map
          (Scheme.Modules.scale (P.torsor.associatedBundle V) (constantFunction _ ⊤ c)) =
      SchemeTorsor.bundleComparison (Bun.Hom.map (𝟙 P)) V := by
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext s
  refine Subtype.ext ?_
  refine (constantFunction_smul (V := V) P.torsor.proj.left c _ _).trans ?_
  exact smul_totalPullback hV P.torsor.schemeAct_proj _ (Over.w (C ◁ 𝟙 P.base)) _ _
    (lift_constant_act_left g P.torsor) rfl s

variable (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))

include hV in
/-- If `g` acts on `V` as the scalar `c`, the map of associated bundles along the automorphism by
`g`, followed by multiplication by `c`, is the map along the identity. -/
theorem associatedBundleMap_centralMap :
    Bun.associatedBundleMap V (centralMap hg P) ≫
        Scheme.Modules.scale (P.torsor.associatedBundle V) (constantFunction _ ⊤ c) =
      Bun.associatedBundleMap V (𝟙 P) := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Adjunction.homEquiv_naturality_right_symm _ _ _).symm.trans
    (congrArg _ (bundleComparison_centralMap hg hV P))

include hV in
/-- If `g` acts on `V` as the scalar `c`, the map of the associated bundles tensored with `L` along
the automorphism by `g`, followed by multiplication by `c`, is the map along the identity. -/
theorem twistedBundleComparison_centralMap (L : C.left.Modules) :
    Bun.twistedBundleComparison V L (centralMap hg P) ≫
        Scheme.Modules.scale (Bun.twistedBundle V L P) (constantFunction (C ⊗ P.base) ⊤ c) =
      Bun.twistedBundleComparison V L (𝟙 P) := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  have h : Scheme.Modules.scale (Bun.twistedBundle V L P) (constantFunction (C ⊗ P.base) ⊤ c) =
      Scheme.Modules.tensorMap (Scheme.Modules.scale (P.torsor.associatedBundle V)
        (constantFunction _ ⊤ c)) (𝟙 _) := by
    refine Eq.trans ?_ (congrArg (Scheme.Modules.tensorMap _) (Scheme.Modules.scale_one _))
    exact (congrArg (Scheme.Modules.scale _) (_root_.mul_one _).symm).trans
      (Scheme.Modules.tensorMap_scale _ _ _ _).symm
  refine (congrArg (_ ≫ ·) h).trans ?_
  refine (Scheme.Modules.tensorMap_comp _ _ _ _).symm.trans ?_
  refine congrArg₂ Scheme.Modules.tensorMap (associatedBundleMap_centralMap hg hV P)
    ((Category.comp_id _).trans ?_)
  refine eq_of_heq (comp_heq_comp ?_ ?_ ?_ ?_ ?_ ?_ (Scheme.Modules.heq_pullbackCongr L ?_ ?_ _ _))
  all_goals rfl

include hV in
/-- Up to the comparison of the identity a central automorphism acts on `D(V_P ⊗ L)` as the scalar
on `V_P ⊗ L` does. -/
theorem map_centralMap (L : C.left.Modules)
    (h : constantFunction (C ⊗ P.base) ⊤ c * constantFunction (C ⊗ P.base) ⊤ c⁻¹ = 1) :
    (Bun.detCohomologyModule V L).map (𝟙 P) =
      (Bun.detCohomologyModule V L).map (centralMap hg P) ≫
        detCohomologyMap
          (Scheme.Modules.scaleIso (Bun.twistedBundle V (Bun.perfectTwist L) P) _ _ h) := by
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  have h₁ := detCohomologyHom_comp (f := C.hom) (S := P.base)
    (Bun.twistedBundleMap V L (centralMap hg P))
    (Scheme.Modules.scaleIso (Bun.twistedBundle V (Bun.perfectTwist L) P) _ _ h)
  refine Eq.trans ?_ h₁
  exact congrArg detCohomologyHom
    (twistedBundleComparison_centralMap hg hV P (Bun.perfectTwist L)).symm

/-- A constant function on the product acts on sections as the constant function on the base. -/
theorem scale_constantFunction_app {S : Over (Spec (CommRingCat.of k))}
    {E : (DetCohomology.Total C.hom S).Modules} (c : k) (A : C.left.Opens) (W : S.left.Opens)
    (m : Γ(E, DetCohomology.box C.hom S A W)) :
    (Scheme.Modules.scale E (constantFunction (C ⊗ S) ⊤ c)).app _ m =
      DetCohomology.act (constantFunction S W c) m := by
  refine congrArg
    (fun r : Γ(DetCohomology.Total C.hom S, DetCohomology.box C.hom S A W) => r • m) ?_
  refine (res_constantFunction (C ⊗ S) c _).trans ?_
  exact ((overMap (W := W) (W' := DetCohomology.box C.hom S A W) (snd C S).left (Over.w (snd C S))
    (DetCohomology.box_le_preimage A W)).commutes c).symm

include hV in
/-- **The centre on determinants of cohomology.** Let a central rational point of the group act on
`V` as the scalar `c`. Sections of `D(V_P ⊗ L)` are then, in the value at a resolution of ranks `n₀`
and `n₁`, the multiples by `c ^ n₀ / c ^ n₁` of their inverse images along its automorphism of `P`:
the exponent is the Euler characteristic. -/
theorem value_map_centralMap (hc : c ≠ 0) (L : C.left.Modules) {U : P.base.left.Opens}
    (ω : Γ((Scheme.Modules.pullback (𝟙 P.base : P.base ⟶ P.base).left).obj
      ((Bun.detCohomologyModule V L).obj P), U))
    (W : P.base.left.affineOpens) (hW : W.1 ≤ U)
    (a : DetCohomology.Resolution (Bun.twistedBundle V (Bun.perfectTwist L) P) W) :
    DetCohomology.value (((Bun.detCohomologyModule V L).map (𝟙 P)).app U ω) W hW a =
      constantFunction P.base W.1 (c ^ a.rank₀ / c ^ a.rank₁) *
        DetCohomology.value (((Bun.detCohomologyModule V L).map (centralMap hg P)).app U ω)
          W hW a := by
  have h : constantFunction (C ⊗ P.base) ⊤ c * constantFunction (C ⊗ P.base) ⊤ c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have hr : constantFunction P.base W.1 c * constantFunction P.base W.1 c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  rw [map_centralMap hg hV P L h, div_eq_mul_inv, ← inv_pow, map_mul, map_pow, map_pow]
  exact value_detCohomologyMap_of_act (f := C.hom) (S := P.base)
    (Scheme.Modules.scaleIso (Bun.twistedBundle V (Bun.perfectTwist L) P) _ _ h) _ hW a hr
    fun A m => scale_constantFunction_app c⁻¹ A W.1 m

end Families

end FurtherNotions.BunCentre
