import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.LanglandsTheory.PointsDescend.DiscPoints
import Canon.Lemmas.LanglandsTheory.PointsDescend.Lattice
import Canon.Lemmas.LanglandsTheory.PointsDescend.NodeDiscAffine
import Canon.Lemmas.LanglandsSpectral.HK.Torsor.DiscDescent

/-!
# Families of torsors on a disc that agree on the punctured disc descend

Finitely many torsors on a disc without punctures with maps to one torsor on the punctured disc
come from a finitely generated subalgebra to which the points descend: one of them descends as the
disc is complete, and the others as its modifications.

## Main result

* `LanglandsTheory.PointsDescend.exists_disc_family_descend_of_torsor`,
  `LanglandsTheory.PointsDescend.exists_disc_family_descend`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open RightComodule (IsNormalizedIntegral)

namespace LanglandsTheory.PointsDescend

/-- The transport back along a bijection of bases. -/
theorem exists_hom_back {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B]
    [Algebra k B] [CommRing B'] [Algebra k B'] (e : B ≃ₐ[k] B') (T : AffineTorsor k H B) :
    ∃ b : AffineTorsor.Hom e.symm.toAlgHom (T.baseChange e.toAlgHom) T,
      ∀ a, b.toAlgHom ((T.baseChangeHom e.toAlgHom).toAlgHom a) = a := by
  obtain ⟨b, hb, -⟩ := (T.baseChangeHom e.toAlgHom).existsUnique_extend (χ := e.symm.toAlgHom)
    (χ' := AlgHom.id k B) (fun a => (e.symm_apply_apply a).symm) (AffineTorsor.Hom.id T)
  exact ⟨b, fun a => DFunLike.congr_fun hb a⟩

/-- **A family of torsors with maps to one torsor over a larger base moves along bijections of
the bases**, with its maps to a family of the same kind and with the sections of its members. -/
theorem exists_family_transport {k H B K B' K' O L O' L' : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing B] [Algebra k B] [CommRing K] [Algebra k K] [CommRing B']
    [Algebra k B'] [CommRing K'] [Algebra k K'] [CommRing O] [Algebra k O] [CommRing L]
    [Algebra k L] [CommRing O'] [Algebra k O'] [CommRing L'] [Algebra k L']
    {w : B →ₐ[k] K} {w' : B' →ₐ[k] K'} {φ : B →ₐ[k] B'} {φK : K →ₐ[k] K'}
    {ι : O →ₐ[k] L} {ι' : O' →ₐ[k] L'} {d : O →ₐ[k] O'} {dK : L →ₐ[k] L'}
    (e : B ≃ₐ[k] O) (eK : K ≃ₐ[k] L) (e' : B' ≃ₐ[k] O') (eK' : K' ≃ₐ[k] L')
    (hsq : ∀ b, eK (w b) = ι (e b)) (hsq' : ∀ b, eK' (w' b) = ι' (e' b))
    (hd : ∀ b, e' (φ b) = d (e b)) (hdK : ∀ b, eK' (φK b) = dK (eK b))
    (hι : ∀ o, dK (ι o) = ι' (d o))
    {W : Type*} {T' : W → AffineTorsor k H B'} {TK' : AffineTorsor k H K'}
    (f' : ∀ i, AffineTorsor.Hom w' (T' i) TK')
    {fd : ∀ i, AffineTorsor.Hom ι' ((T' i).baseChange e'.toAlgHom)
      (TK'.baseChange eK'.toAlgHom)}
    (hfd : ∀ i a, (fd i).toAlgHom (((T' i).baseChangeHom e'.toAlgHom).toAlgHom a) =
      (TK'.baseChangeHom eK'.toAlgHom).toAlgHom ((f' i).toAlgHom a))
    {Q : W → AffineTorsor k H O} {P : AffineTorsor k H L} (g : ∀ i, AffineTorsor.Hom ι (Q i) P)
    (M : ∀ i, AffineTorsor.Hom d (Q i) ((T' i).baseChange e'.toAlgHom))
    (G : AffineTorsor.Hom dK P (TK'.baseChange eK'.toAlgHom))
    (hgM : ∀ i a, (fd i).toAlgHom ((M i).toAlgHom a) = G.toAlgHom ((g i).toAlgHom a)) :
    ∃ (T : W → AffineTorsor k H B) (TK : AffineTorsor k H K)
      (f : ∀ i, AffineTorsor.Hom w (T i) TK) (m : ∀ i, AffineTorsor.Hom φ (T i) (T' i))
      (gK : AffineTorsor.Hom φK TK TK'),
      (∀ i a, gK.toAlgHom ((f i).toAlgHom a) = (f' i).toAlgHom ((m i).toAlgHom a)) ∧
      ∀ i (σ : (Q i).A →ₐ[k] O) (s' : (T' i).A →ₐ[k] B')
        (s'' : ((T' i).baseChange e'.toAlgHom).A →ₐ[k] O'),
        (∀ o, σ (algebraMap O (Q i).A o) = o) → (∀ b, s' (algebraMap B' (T' i).A b) = b) →
        (∀ o, s'' (algebraMap O' ((T' i).baseChange e'.toAlgHom).A o) = o) →
        (∀ a, s'' (((T' i).baseChangeHom e'.toAlgHom).toAlgHom a) = e' (s' a)) →
        (∀ a, s'' ((M i).toAlgHom a) = d (σ a)) →
        ∃ s : (T i).A →ₐ[k] B, (∀ b, s (algebraMap B (T i).A b) = b) ∧
          ∀ a, s' ((m i).toAlgHom a) = φ (s a) := by
  have hw : ∀ b, eK.symm (ι b) = w (e.symm b) := fun b => by
    rw [AlgEquiv.symm_apply_eq, hsq, e.apply_symm_apply]
  have hw' : ∀ b, eK'.symm (ι' b) = w' (e'.symm b) := fun b => by
    rw [AlgEquiv.symm_apply_eq, hsq', e'.apply_symm_apply]
  have hv : ∀ b, e'.symm (d b) = φ (e.symm b) := fun b => by
    rw [AlgEquiv.symm_apply_eq, hd, e.apply_symm_apply]
  have hvK : ∀ b, eK'.symm (dK b) = φK (eK.symm b) := fun b => by
    rw [AlgEquiv.symm_apply_eq, hdK, eK.apply_symm_apply]
  choose back hback using fun i => exists_hom_back e' (T' i)
  obtain ⟨backK, hbackK⟩ := exists_hom_back eK' TK'
  have hbk : ∀ i a, backK.toAlgHom ((fd i).toAlgHom a) =
      (f' i).toAlgHom ((back i).toAlgHom a) := fun i a => by
    have := AffineTorsor.Hom.extend_unique ((T' i).baseChangeHom e'.toAlgHom)
      (e := backK.comp (fd i) (χ := eK'.symm.toAlgHom.comp ι') fun _ => rfl)
      (e' := (f' i).comp (back i) hw')
      (AlgHom.ext fun t =>
        ((congrArg backK.toAlgHom (hfd i t)).trans (hbackK _)).trans
          (congrArg (f' i).toAlgHom (hback i t)).symm)
    exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom this) a
  choose f hf _ using fun i => ((Q i).baseChangeHom e.symm.toAlgHom).existsUnique_extend
    (χ := w) (χ' := eK.symm.toAlgHom.comp ι) hw
    ((P.baseChangeHom eK.symm.toAlgHom).comp (g i) fun _ => rfl)
  choose m hm _ using fun i => ((Q i).baseChangeHom e.symm.toAlgHom).existsUnique_extend
    (χ := φ) (χ' := e'.symm.toAlgHom.comp d) hv ((back i).comp (M i) fun _ => rfl)
  obtain ⟨gK, hgK, -⟩ := (P.baseChangeHom eK.symm.toAlgHom).existsUnique_extend
    (χ := φK) (χ' := eK'.symm.toAlgHom.comp dK) hvK (backK.comp G fun _ => rfl)
  refine ⟨fun i => (Q i).baseChange e.symm.toAlgHom, P.baseChange eK.symm.toAlgHom, f, m, gK,
    fun i a => ?_, fun i σ s' s'' hσ hs' hs₀ hs₁ hs₂ => ?_⟩
  swap
  · obtain ⟨s, ⟨hs, hsb⟩, -⟩ := ((Q i).baseChangeHom e.symm.toAlgHom).existsUnique_algHom
      (e.symm.toAlgHom.comp σ) (AlgHom.id k B) fun o => congrArg e.symm (hσ o)
    refine ⟨s, DFunLike.congr_fun hsb, fun a => DFunLike.congr_fun
      (((Q i).baseChangeHom e.symm.toAlgHom).algHom_ext (h := s'.comp (m i).toAlgHom)
        (h' := φ.comp s) (fun q => ?_) fun b => ?_) a⟩
    · show s' ((m i).toAlgHom (((Q i).baseChangeHom e.symm.toAlgHom).toAlgHom q)) =
        φ (s (((Q i).baseChangeHom e.symm.toAlgHom).toAlgHom q))
      rw [show s (((Q i).baseChangeHom e.symm.toAlgHom).toAlgHom q) = e.symm (σ q) from
          DFunLike.congr_fun hs q,
        show (m i).toAlgHom (((Q i).baseChangeHom e.symm.toAlgHom).toAlgHom q) =
          (back i).toAlgHom ((M i).toAlgHom q) from DFunLike.congr_fun (hm i) q,
        ← hv, ← hs₂]
      obtain ⟨t, ⟨-, -⟩, huniq⟩ := ((T' i).baseChangeHom e'.toAlgHom).existsUnique_algHom s'
        e'.symm.toAlgHom fun b => (hs' b).trans (e'.symm_apply_apply b).symm
      refine DFunLike.congr_fun ((huniq (s'.comp (back i).toAlgHom) ⟨?_, ?_⟩).trans
        (huniq (e'.symm.toAlgHom.comp s'') ⟨?_, ?_⟩).symm) ((M i).toAlgHom q)
      · exact AlgHom.ext fun a => congrArg s' (hback i a)
      · exact AlgHom.ext fun o => (congrArg s' ((back i).map_algebraMap o)).trans (hs' _)
      · exact AlgHom.ext fun a => (congrArg e'.symm (hs₁ a)).trans (e'.symm_apply_apply _)
      · exact AlgHom.ext fun o => congrArg e'.symm (hs₀ o)
    · exact ((congrArg s' ((m i).map_algebraMap b)).trans (hs' _)).trans
        (congrArg φ (DFunLike.congr_fun hsb b)).symm
  have hχ : ∀ b, φK.comp w b = w' (φ b) := fun b => eK'.injective (by
    show eK' (φK (w b)) = _
    rw [hdK, hsq, hι, hsq', hd])
  have := AffineTorsor.Hom.extend_unique ((Q i).baseChangeHom e.symm.toAlgHom)
    (e := gK.comp (f i) (χ := φK.comp w) fun _ => rfl) (e' := (f' i).comp (m i) hχ)
    (AlgHom.ext fun q =>
      ((congrArg gK.toAlgHom (DFunLike.congr_fun (hf i) q)).trans
        (DFunLike.congr_fun hgK ((g i).toAlgHom q))).trans
        (((congrArg backK.toAlgHom (hgM i q).symm).trans (hbk i _)).trans
          (congrArg (f' i).toAlgHom (DFunLike.congr_fun (hm i) q)).symm))
  exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom this) a

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

/-- The affine form: finitely many torsors on the disc of a tuple with maps to one on the punctured
disc descend as soon as one of them does, with its sections that descend. -/
theorem exists_affine_family_descend {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    {A : Type u} [CommRing A] [Algebra k A] {I : Type u} [Fintype I]
    {y : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)} {S₁ : Subalgebra k A} (hS₁ : S₁.FG)
    {x₁ : I → ((Spec (.of S₁)).asOver (Spec (.of k)) ⟶ X)}
    (hy₁ : ∀ i, y i = algHomEquivSpec S₁.val ≫ x₁ i) {W : Type*} [Finite W] (w₀ : W)
    {Td : W → AffineTorsor k H (discRing y)} {Pd : AffineTorsor k H (puncturedRing y)}
    (fd : ∀ w, AffineTorsor.Hom
      (IsScalarTower.toAlgHom k (discRing y) (puncturedRing y)) (Td w) Pd)
    (T : AffineTorsor k H (discRing x₁)) (G₀ : AffineTorsor.Hom (discHom hy₁) T (Td w₀)) :
    ∃ (S : Subalgebra k A) (h : S₁ ≤ S)
      (hy : ∀ j, y j = algHomEquivSpec S.val ≫ paramTuple x₁ (Subalgebra.inclusion h) j)
      (Q : W → AffineTorsor k H (discRing (paramTuple x₁ (Subalgebra.inclusion h))))
      (P : AffineTorsor k H (puncturedRing (paramTuple x₁ (Subalgebra.inclusion h))))
      (g : ∀ w, AffineTorsor.Hom (IsScalarTower.toAlgHom k _ _) (Q w) P)
      (M : ∀ w, AffineTorsor.Hom (discHom hy) (Q w) (Td w))
      (G : AffineTorsor.Hom (puncturedHom hy) P Pd),
      S.FG ∧ (∀ w a, (fd w).toAlgHom ((M w).toAlgHom a) = G.toAlgHom ((g w).toAlgHom a)) ∧
      ∀ (σ : T.A →ₐ[k] discRing x₁) (s' : (Td w₀).A →ₐ[k] discRing y),
        (∀ b, σ (algebraMap (discRing x₁) T.A b) = b) →
        (∀ b, s' (algebraMap (discRing y) (Td w₀).A b) = b) →
        (∀ a, s' (G₀.toAlgHom a) = discHom hy₁ (σ a)) →
        ∃ s : (Q w₀).A →ₐ[k] discRing (paramTuple x₁ (Subalgebra.inclusion h)),
          (∀ b, s (algebraMap _ (Q w₀).A b) = b) ∧
            ∀ a, s' ((M w₀).toAlgHom a) = discHom hy (s a) := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨n, c, hc, htop⟩ := exists_comatrix_adjoin_eq_top k H
  let _ : Algebra S₁ A := S₁.toAlgebra
  have hyR : ∀ j, y j = algHomEquivSpec (IsScalarTower.toAlgHom k S₁ A) ≫ x₁ j := hy₁
  choose t ht using fun w =>
    exists_finset_modification_descend hc htop hμ hyR G₀ (fd w₀) (fd w)
  let S : Subalgebra k A :=
    S₁ ⊔ Algebra.adjoin k ((Finset.univ.biUnion t : Finset A) : Set A)
  have h₁ : S₁ ≤ S := le_sup_left
  let x := paramTuple x₁ (Subalgebra.inclusion h₁)
  let _ : Algebra S₁ S := (Subalgebra.inclusion h₁).toRingHom.toAlgebra
  let _ : Algebra S A := S.toAlgebra
  have : IsScalarTower k S₁ S := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k S A := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower S₁ S A := .of_algebraMap_eq fun _ => rfl
  have hx' : ∀ j, x j = algHomEquivSpec (IsScalarTower.toAlgHom k S₁ S) ≫ x₁ j := fun _ => rfl
  have hy : ∀ j, y j = algHomEquivSpec (IsScalarTower.toAlgHom k S A) ≫ x j :=
    fun j => (hy₁ j).trans (by
      rw [hx', ← Category.assoc, ← algHomEquivSpec_comp]
      rfl)
  have hcomp : (discHom hy).comp (discHom hx') = discHom hyR :=
    discHom_comp _ _ _ (AlgHom.ext fun _ => rfl)
  let T₁ := T.baseChange (discHom hx')
  let F := T.baseChangeHom (discHom hx')
  obtain ⟨G₁, hG₁, -⟩ := F.existsUnique_extend (χ := discHom hy)
    (χ' := discHom hyR) (fun b => (DFunLike.congr_fun hcomp b).symm) G₀
  let P₁ := T₁.baseChange (IsScalarTower.toAlgHom k (discRing x) (puncturedRing x))
  let f₁ := T₁.baseChangeHom (IsScalarTower.toAlgHom k (discRing x) (puncturedRing x))
  obtain ⟨G, hG, -⟩ := f₁.existsUnique_extend (χ := puncturedHom hy)
    (χ' := (IsScalarTower.toAlgHom k (discRing y) (puncturedRing y)).comp (discHom hy))
    (fun b => (puncturedHom_algebraMap hy b).symm) ((fd w₀).comp G₁ fun _ => rfl)
  have key : ∀ w, ∃ (Q : AffineTorsor k H (discRing x))
      (g : AffineTorsor.Hom (IsScalarTower.toAlgHom k _ _) Q P₁)
      (M : AffineTorsor.Hom (discHom hy) Q (Td w)),
      (∀ a, (fd w).toAlgHom (M.toAlgHom a) = G.toAlgHom (g.toAlgHom a)) ∧
        (w = w₀ → ∀ (σ : T.A →ₐ[k] discRing x₁) (s' : (Td w).A →ₐ[k] discRing y)
          (G' : AffineTorsor.Hom (discHom hy₁) T (Td w)), HEq G₀ G' →
          (∀ b, σ (algebraMap (discRing x₁) T.A b) = b) →
          (∀ b, s' (algebraMap (discRing y) (Td w).A b) = b) →
          (∀ a, s' (G'.toAlgHom a) = discHom hy₁ (σ a)) →
          ∃ s : Q.A →ₐ[k] discRing x, (∀ b, s (algebraMap _ Q.A b) = b) ∧
            ∀ a, s' (M.toAlgHom a) = discHom hy (s a)) := by
    intro w
    by_cases e : w = w₀
    · subst e
      refine ⟨T₁, f₁, G₁, fun a => (DFunLike.congr_fun hG a).symm,
        fun _ σ s' G' hG' hσ hs' hss => ?_⟩
      obtain rfl := eq_of_heq hG'
      obtain ⟨s, ⟨hs, hsb⟩, -⟩ := F.existsUnique_algHom ((discHom hx').comp σ) (AlgHom.id k _)
        fun b => congrArg (discHom hx') (hσ b)
      refine ⟨s, DFunLike.congr_fun hsb, fun a => DFunLike.congr_fun
        (F.algHom_ext (h := s'.comp G₁.toAlgHom) (h' := (discHom hy).comp s) (fun z => ?_)
          fun b => ?_) a⟩
      · show s' (G₁.toAlgHom (F.toAlgHom z)) = discHom hy (s (F.toAlgHom z))
        rw [show s (F.toAlgHom z) = _ from DFunLike.congr_fun hs z,
          show G₁.toAlgHom (F.toAlgHom z) = G₀.toAlgHom z from DFunLike.congr_fun hG₁ z, hss]
        exact (DFunLike.congr_fun hcomp (σ z)).symm
      · exact ((congrArg s' (G₁.map_algebraMap b)).trans (hs' _)).trans
          (congrArg (discHom hy) (DFunLike.congr_fun hsb b)).symm
    · obtain ⟨Q, g, M, h⟩ := ht w S Subtype.val_injective
        (fun a ha => ⟨⟨a, le_sup_right (a := S₁) (Algebra.subset_adjoin (Finset.mem_coe.2
          (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, ha⟩)))⟩, rfl⟩)
        x hx' hy T₁ P₁ f₁ F G₁ G (fun a => DFunLike.congr_fun hG₁ a)
        fun a => (DFunLike.congr_fun hG a).symm
      exact ⟨Q, g, M, h, fun h' => absurd h' e⟩
  choose Q g M hgM hsec using key
  exact ⟨S, h₁, hy, Q, P₁, g, M, G, hS₁.sup (Subalgebra.fg_adjoin_finset _), hgM,
    fun σ s' => hsec w₀ rfl σ s' G₀ HEq.rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Torsors on a disc that agree on the punctured disc descend as soon as one of them does**,
with a section of that one that descends. -/
theorem exists_disc_family_descend_of_torsor {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    {D' : PuncturedDiscData X} {I : Type u} [Fintype I]
    {y : I → (testScheme D'.algebra ⟶ X)} (hy' : Function.Injective y)
    (hmem' : ∀ i, y i ∈ D'.points)
    {χ' : discFunctions D' →ₐ[k] discRing y}
    {χK' : discFunctions (punctureAll D') →ₐ[k] puncturedRing y} (hχ' : Function.Bijective χ')
    (hK' : Function.Bijective χK')
    (hsq' : ∀ b, χK' (discFunctionsMap (toPunctureAll D') b) =
      algebraMap (discRing y) (puncturedRing y) (χ' b))
    (hχe' : ∀ s, χ' ((toPuncturedAt D'.tuple D'.puncturedLabels).hom s) =
      (isSubtuple_tuple hy' hmem').discMap s)
    {S₁ : Subalgebra k D'.algebra} (hS₁ : S₁.FG) {x₁ : I → (testScheme (subAlg S₁) ⟶ X)}
    (hy₁ : ∀ i, y i = testHom (subVal S₁) ≫ x₁ i) {W : Type*} [Finite W] (w₀ : W)
    {T' : W → AffineTorsor k H (discFunctions D')}
    {TK' : AffineTorsor k H (discFunctions (punctureAll D'))}
    (f' : ∀ w, AffineTorsor.Hom (discFunctionsMap (toPunctureAll D')) (T' w) TK')
    (T₁ : AffineTorsor k H (discRing x₁))
    (G₀ : AffineTorsor.Hom (discHom hy₁) T₁
      ((T' w₀).baseChange (AlgEquiv.ofBijective χ' hχ').toAlgHom)) :
    ∃ (S : Subalgebra k D'.algebra) (h : S₁ ≤ S), S.FG ∧
      ∀ (p p₀ : Finset (testScheme (subAlg S) ⟶ X)) (hp : p₀ ⊆ p), p₀ = ∅ →
      (∀ i, testHom (subIncl h) ≫ x₁ i ∈ p) → (∀ q ∈ p, ∃ i, testHom (subIncl h) ≫ x₁ i = q) →
      ∀ (φ : (⟨subAlg S, p, p₀, hp⟩ : PuncturedDiscData X) ⟶ D'), φ.map = subVal S →
      ∀ (φK : punctureAll (⟨subAlg S, p, p₀, hp⟩ : PuncturedDiscData X) ⟶ punctureAll D'),
        φK.map = subVal S →
        ∃ (T : W → AffineTorsor k H (discFunctions (⟨subAlg S, p, p₀, hp⟩ : PuncturedDiscData X)))
          (TK : AffineTorsor k H
            (discFunctions (punctureAll (⟨subAlg S, p, p₀, hp⟩ : PuncturedDiscData X))))
          (f : ∀ w, AffineTorsor.Hom (discFunctionsMap (toPunctureAll _)) (T w) TK)
          (g : ∀ w, AffineTorsor.Hom (discFunctionsMap φ) (T w) (T' w))
          (gK : AffineTorsor.Hom (discFunctionsMap φK) TK TK'),
          (∀ w a, gK.toAlgHom ((f w).toAlgHom a) = (f' w).toAlgHom ((g w).toAlgHom a)) ∧
          ∀ (σ : T₁.A →ₐ[k] discRing x₁)
            (s' : (T' w₀).A →ₐ[k] discFunctions D')
            (s'' : ((T' w₀).baseChange (AlgEquiv.ofBijective χ' hχ').toAlgHom).A →ₐ[k] discRing y),
            (∀ b, σ (algebraMap _ T₁.A b) = b) →
            (∀ b, s' (algebraMap (discFunctions D') (T' w₀).A b) = b) →
            (∀ b, s'' (algebraMap (discRing y) _ b) = b) →
            (∀ a, s'' (((T' w₀).baseChangeHom _).toAlgHom a) = χ' (s' a)) →
            (∀ a, s'' (G₀.toAlgHom a) = discHom hy₁ (σ a)) →
            ∃ s : (T w₀).A →ₐ[k] discFunctions (⟨subAlg S, p, p₀, hp⟩ : PuncturedDiscData X),
              (∀ b, s (algebraMap _ (T w₀).A b) = b) ∧
                ∀ a, s' ((g w₀).toAlgHom a) = discFunctionsMap φ (s a) := by
  let e' := AlgEquiv.ofBijective χ' hχ'
  let eK' := AlgEquiv.ofBijective χK' hK'
  choose fd hfd _ using fun w => ((T' w).baseChangeHom e'.toAlgHom).existsUnique_extend
    (χ := IsScalarTower.toAlgHom k (discRing y) (puncturedRing y))
    (χ' := eK'.toAlgHom.comp (discFunctionsMap (toPunctureAll D'))) (fun b => hsq' b)
    ((TK'.baseChangeHom eK'.toAlgHom).comp (f' w) fun _ => rfl)
  obtain ⟨S, h, hy, Q, P, g, M, G, hS, hgM, hsec⟩ :=
    exists_affine_family_descend hμ hS₁ hy₁ w₀ fd T₁ G₀
  refine ⟨S, h, hS, ?_⟩
  intro p p₀ hp hp₀ hmem hall φ hφ φK hφK
  let D : PuncturedDiscData X := ⟨subAlg S, p, p₀, hp⟩
  let x : I → (testScheme (subAlg S) ⟶ X) := fun i => testHom (subIncl h) ≫ x₁ i
  have hx : Function.Injective x := fun i j e => hy' ((hy i).trans ((congrArg (_ ≫ ·) (show x i = x j from e)).trans (hy j).symm))
  obtain ⟨χ, χK, hχ, hK, hsq, hχe⟩ :=
    exists_discFunctions_iso (D := D) (x := x) hp₀ hx hmem hall
  obtain ⟨m, me, mm⟩ := φ
  obtain rfl : m = subVal S := hφ
  let φ' : D ⟶ D' := ⟨subVal S, me, mm⟩
  have hy₂ : ∀ j, y j = algHomEquivSpec φ'.map.hom ≫ x j := hy
  have hnat : ∀ b, χ' (discFunctionsMap φ' b) = discHom hy₂ (χ b) :=
    discFunctions_natural (D := D) (x := x) hp₀ hx hmem hy' hmem' hχe hχe' φ' hy₂
  have hnatK : ∀ b, χK' (discFunctionsMap φK b) = puncturedHom hy₂ (χK b) :=
    puncturedFunctions_natural (D := D) (x := x) (f := φ') hχ hK hsq hsq' φK hφK hy₂ hnat
  obtain ⟨T, TK, f, m, gK, hg, hs⟩ :=
    exists_family_transport (AlgEquiv.ofBijective χ hχ) (AlgEquiv.ofBijective χK hK) e' eK'
      hsq hsq' hnat hnatK (fun o => puncturedHom_algebraMap hy o) f'
      (fun w a => DFunLike.congr_fun (hfd w) a) g M G hgM
  refine ⟨T, TK, f, m, gK, hg, fun σ s' s'' hσ hs' hs₀ hs₁ hs₂ => ?_⟩
  obtain ⟨σ₂, hσ₂, hσ₂'⟩ := hsec σ s'' hσ hs₀ hs₂
  exact hs w₀ σ₂ s' s'' hσ₂ hs' hs₀ hs₁ hσ₂'

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Torsors on a disc that agree on the punctured disc descend to a finitely generated
subalgebra.** -/
theorem exists_disc_family_descend {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    {D' : PuncturedDiscData X} (hD' : D'.punctured = ∅) {I : Type u} [Fintype I]
    {y : I → (testScheme D'.algebra ⟶ X)} (hy' : Function.Injective y)
    (hmem' : ∀ i, y i ∈ D'.points) (hall' : ∀ q ∈ D'.points, ∃ i, y i = q)
    {S₀ : Subalgebra k D'.algebra} (hS₀ : S₀.FG) {x₀ : I → (testScheme (subAlg S₀) ⟶ X)}
    (hy₀ : ∀ i, y i = testHom (subVal S₀) ≫ x₀ i) {W : Type*} [Finite W] (w₀ : W)
    {T' : W → AffineTorsor k H (discFunctions D')}
    {TK' : AffineTorsor k H (discFunctions (punctureAll D'))}
    (f' : ∀ w, AffineTorsor.Hom (discFunctionsMap (toPunctureAll D')) (T' w) TK') :
    ∃ (S : Subalgebra k D'.algebra) (h : S₀ ≤ S), S.FG ∧
      ∀ (p p₀ : Finset (testScheme (subAlg S) ⟶ X)) (hp : p₀ ⊆ p), p₀ = ∅ →
      (∀ i, testHom (subIncl h) ≫ x₀ i ∈ p) → (∀ q ∈ p, ∃ i, testHom (subIncl h) ≫ x₀ i = q) →
      ∀ (φ : (⟨subAlg S, p, p₀, hp⟩ : PuncturedDiscData X) ⟶ D'), φ.map = subVal S →
      ∀ (φK : punctureAll (⟨subAlg S, p, p₀, hp⟩ : PuncturedDiscData X) ⟶ punctureAll D'),
        φK.map = subVal S →
        ∃ (T : W → AffineTorsor k H (discFunctions (⟨subAlg S, p, p₀, hp⟩ : PuncturedDiscData X)))
          (TK : AffineTorsor k H
            (discFunctions (punctureAll (⟨subAlg S, p, p₀, hp⟩ : PuncturedDiscData X))))
          (f : ∀ w, AffineTorsor.Hom (discFunctionsMap (toPunctureAll _)) (T w) TK)
          (g : ∀ w, AffineTorsor.Hom (discFunctionsMap φ) (T w) (T' w))
          (gK : AffineTorsor.Hom (discFunctionsMap φK) TK TK'),
          ∀ w a, gK.toAlgHom ((f w).toAlgHom a) = (f' w).toAlgHom ((g w).toAlgHom a) := by
  obtain ⟨χ', χK', hχ', hK', hsq', hχe'⟩ := exists_discFunctions_iso hD' hy' hmem' hall'
  obtain ⟨S₁, h₀, hy₁, hS₁, T, ⟨G₀⟩⟩ := exists_discTorsor_descended hμ
    ((T' w₀).baseChange (AlgEquiv.ofBijective χ' hχ').toAlgHom) hS₀ x₀ hy₀
  obtain ⟨S, h, hS, hfam⟩ := exists_disc_family_descend_of_torsor hμ hy' hmem' hχ' hK'
    hsq' hχe' hS₁ (x₁ := fun i => testHom (subIncl h₀) ≫ x₀ i) hy₁ w₀ f' T G₀
  refine ⟨S, h₀.trans h, hS, fun p p₀ hp hp₀ hmem hall φ hφ φK hφK => ?_⟩
  have e : ∀ i, testHom (subIncl h) ≫ testHom (subIncl h₀) ≫ x₀ i =
      testHom (subIncl (h₀.trans h)) ≫ x₀ i := fun i => by
    rw [← Category.assoc, ← PuncturedDiscData.testHom_comp]
    rfl
  obtain ⟨T, TK, f, g, gK, hg, -⟩ := hfam p p₀ hp hp₀ (fun i => (e i).symm ▸ hmem i)
    (fun q hq => (hall q hq).imp fun i hi => (e i).trans hi) φ hφ φK hφK
  exact ⟨T, TK, f, g, gK, hg⟩

end LanglandsTheory.PointsDescend
