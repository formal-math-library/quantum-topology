/-
Geometric points of a quotient glued from charts.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Degeneration
import Canon.Lemmas.FurtherProofs.BundleQuotient.Separated
import Canon.StatementNotions.ModuliSpace

/-!
# Points of the moduli space

Let charts modulo a connected linearly reductive group cover a stack.  The points of the scheme
glued from their quotients, with values in an algebraically closed field, are the classes of objects
up to S-equivalence, so this scheme is a moduli space.

## Main results

* `AlgebraicGeometry.QuotientCharts.Quotient.exists_lift`: every point comes from an object.
* `AlgebraicGeometry.QuotientCharts.Quotient.isSEquivalent_of_eq`,
  `AlgebraicGeometry.QuotientCharts.Quotient.eq_of_isDegeneration`: objects with the same image.
* `AlgebraicGeometry.QuotientCharts.Quotient.isModuliSpace`: the quotient is a moduli space.
-/

noncomputable section

universe u v w

open CategoryTheory Limits RightComodule StatementNotions TensorProduct
open CategoryTheory.Functor.IsFiberedInGroupoids

namespace AlgebraicGeometry.QuotientCharts

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (CommRingCat.of k))} {ι : Type u}
  {A : QuotientCharts H π ι} {μ : H →ₗ[k] k}

/-- Families over points of one chart have maps over the maps of these points. -/
theorem exists_hom_of_comp_eq [π.IsFiberedInGroupoids] {i : ι} {R R' : Type u} [CommRing R]
    [Algebra k R] [CommRing R'] [Algebra k R'] {z z' : Y}
    {e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))}
    {e' : π.obj z' ≅ (Spec (.of R')).asOver (Spec (.of k))} {f : z ⟶ A.obj i} {f' : z' ⟶ A.obj i}
    {b : A.B i →ₐ[k] R} {b' : A.B i →ₐ[k] R'} (hf : A.LiesOver e f b) (hf' : A.LiesOver e' f' b')
    (α : R →ₐ[k] R') (h : α.comp b = b') :
    ∃ l : z' ⟶ z, π.map l ≫ e.hom = e'.hom ≫ algHomEquivSpec α := by
  obtain ⟨l, ⟨hl, -⟩, -⟩ := existsUnique_lift f f' (e'.hom ≫ algHomEquivSpec α ≫ e.inv) (by
    rw [← cancel_mono (A.base i).hom, hf', ← h, algHomEquivSpec_comp]
    simp only [Category.assoc]
    rw [hf, Iso.inv_hom_id_assoc])
  exact ⟨l, by simp [hl]⟩

/-- An object over a field with a map to a chart degenerates to the objects in the closure of its
orbit. -/
theorem isDegeneration_of_isOrbitLimit [π.IsFiberedInGroupoids] [Algebra.FiniteType k H]
    (hA : A.IsAtlas) {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] [IsDomain (K ⊗[k] H)]
    {i : ι} {x y : CostructuredArrow π (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))}
    {e : π.obj x.left ≅ (Spec (.of K)).asOver (Spec (.of k))} (he : e.hom = x.hom)
    {e' : π.obj y.left ≅ (Spec (.of K)).asOver (Spec (.of k))} (he' : e'.hom = y.hom)
    {f : x.left ⟶ A.obj i} {f' : y.left ⟶ A.obj i} {b b' : A.B i →ₐ[k] K} (hf : A.LiesOver e f b)
    (hf' : A.LiesOver e' f' b') (h : (A.isAlgebraCoaction i).IsOrbitLimit b b') :
    IsDegeneration x y := by
  obtain ⟨T, _, _, _, _, _, b₀, t, s, g, hs, ht, hg⟩ := h.exists_family
  let L := Localization.Away s
  obtain ⟨zF, eF, fF, hF⟩ := exists_hom_liesOver (A := A) b₀
  obtain ⟨zU, eU, h₁, h₂, hU₁, hU₂⟩ := hA.exists_hom_translate
    ((IsScalarTower.toAlgHom k K L).comp b) g
  obtain ⟨lF, hlF⟩ := exists_hom_of_comp_eq hF hU₂ (IsScalarTower.toAlgHom k T L) hg
  obtain ⟨lx, hlx⟩ := exists_hom_of_comp_eq hf hU₁ (IsScalarTower.toAlgHom k K L) rfl
  obtain ⟨ly, hly⟩ := exists_hom_of_comp_eq hF hf' (t.restrictScalars k) ht
  have hi : π.map lF ≫ eF.hom ≫ algHomEquivSpec (IsScalarTower.toAlgHom k K T) =
      eU.hom ≫ algHomEquivSpec (IsScalarTower.toAlgHom k K L) := by
    have h₃ : (IsScalarTower.toAlgHom k T L).comp (IsScalarTower.toAlgHom k K T) =
        IsScalarTower.toAlgHom k K L :=
      AlgHom.ext fun a ↦ (IsScalarTower.algebraMap_apply K T L a).symm
    rw [reassoc_of% hlF, ← algHomEquivSpec_comp, h₃]
  have hj : π.map ly ≫ eF.hom ≫ algHomEquivSpec (IsScalarTower.toAlgHom k K T) = e'.hom := by
    have h₃ : (t.restrictScalars k).comp (IsScalarTower.toAlgHom k K T) = AlgHom.id k K :=
      AlgHom.ext t.commutes
    rw [reassoc_of% hly, ← algHomEquivSpec_comp, h₃, algHomEquivSpec_id, Category.comp_id]
  let F : CostructuredArrow π (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
    .mk (Y := zF) (eF.hom ≫ algHomEquivSpec (IsScalarTower.toAlgHom k K T))
  let U : CostructuredArrow π (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
    .mk (Y := zU) (eU.hom ≫ algHomEquivSpec (IsScalarTower.toAlgHom k K L))
  let i : U ⟶ F := CostructuredArrow.homMk lF hi
  let p : U ⟶ x := CostructuredArrow.homMk lx (he ▸ hlx)
  let j : y ⟶ F := CostructuredArrow.homMk ly (hj.trans he')
  let eF' : (π.obj zF).left ≅ Spec (.of T) := (Over.forget _).mapIso eF
  let eU' : (π.obj zU).left ≅ Spec (.of L) := (Over.forget _).mapIso eU
  refine ⟨he ▸ e.isIso_hom, he' ▸ e'.isIso_hom, F, U, i, p, j, inferInstance, inferInstance,
    inferInstance, ?_, ?_, ?_⟩
  · have : IsIntegral (Spec (.of T)) := (affine_isIntegral_iff _).mpr inferInstance
    have : Nonempty (π.obj zF).left := ⟨eF'.inv (Classical.arbitrary (Spec (.of T)))⟩
    have h₃ : IsIntegral (π.obj zF).left := isIntegral_of_isOpenImmersion eF'.hom
    exact h₃
  · have h₃ : (π.map lF).left ≫ eF'.hom =
        eU'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap T L)) := congrArg Over.Hom.left hlF
    have h₄ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap T L))) :=
      inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (algebraMap T (Localization.Away s)))))
    have h₅ : IsOpenImmersion (π.map lF).left := by
      rw [(Iso.eq_comp_inv eF').mpr h₃]
      infer_instance
    exact h₅
  · have : Nontrivial L := (IsLocalization.injective L
      (powers_le_nonZeroDivisors_of_noZeroDivisors hs)).nontrivial
    exact ⟨eU'.inv (Classical.arbitrary (PrimeSpectrum L))⟩

/-- A family over a point maps to every family that is given near this point. -/
theorem nonempty_hom_of_subsingleton [π.IsFiberedInGroupoids] {z w : Y}
    [Subsingleton (π.obj z).left] (l : w ⟶ z) [IsOpenImmersion (π.map l).left] {s : (π.obj z).left}
    (hs : s ∈ Set.range (π.map l).left) : Nonempty (z ⟶ w) := by
  have h : Set.range (𝟙 (π.obj z).left : (π.obj z).left ⟶ _) ⊆ Set.range (π.map l).left := by
    rintro t -
    exact Subsingleton.elim s t ▸ hs
  let c : π.obj z ⟶ π.obj w := Over.homMk (IsOpenImmersion.lift (π.map l).left (𝟙 _) h) (by
    rw [← Over.w (π.map l), IsOpenImmersion.lift_fac_assoc, Category.id_comp])
  obtain ⟨m, -⟩ := existsUnique_lift l (𝟙 z) c (by
    rw [π.map_id]
    exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac (π.map l).left (𝟙 _) h))
  exact ⟨m⟩

namespace Quotient

variable (Q : A.Quotient)

/-- A point with values in a field in the image of the quotient of a chart. -/
theorem exists_comp_chart {K : Type u} [Field K] [Algebra k K] {i : ι}
    {p : (Spec (.of K)).asOver (Spec (.of k)) ⟶ Q.pt} {s : Spec (CommRingCat.of K)}
    (h : p.left s ∈ Set.range (Q.chartMap i)) :
    ∃ c : A.invariants i →ₐ[k] K, algHomEquivSpec c ≫ Q.chart i = p := by
  let c : Spec (.of K) ⟶ Spec (.of (A.invariants i)) :=
    IsOpenImmersion.lift (Q.chartMap i) p.left (by
      rintro _ ⟨t, rfl⟩
      exact Subsingleton.elim (α := PrimeSpectrum K) s t ▸ h)
  have hc : c ≫ Q.chartMap i = p.left := IsOpenImmersion.lift_fac _ _ _
  have hw : c ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A.invariants i))) =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    rw [← Q.chartMap_hom, ← Category.assoc, hc]
    exact Over.w p
  let c' : (Spec (.of K)).asOver (Spec (.of k)) ⟶
      (Spec (.of (A.invariants i))).asOver (Spec (.of k)) := Over.homMk c hw
  exact ⟨algHomEquivSpec.symm c', by
    rw [Equiv.apply_symm_apply]
    exact Over.OverMorphism.ext hc⟩

/-- Every geometric point comes from an object. -/
theorem exists_lift [π.IsFiberedInGroupoids] [∀ i, Algebra.FiniteType k (A.B i)]
    (hμ : IsNormalizedIntegral μ) (K : Type u) [Field K] [IsAlgClosed K]
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) (p : Over.mk b ⟶ Q.pt) :
    ∃ (y : Y) (e : π.obj y ≅ Over.mk b), e.hom ≫ p = Q.q.app y := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective b
  let _ : Algebra k K := φ.hom.toAlgebra
  obtain ⟨i, hi⟩ := Q.exists_mem_range (p.left (⊥ : PrimeSpectrum K))
  obtain ⟨c, hc⟩ := Q.exists_comp_chart (K := K) hi
  obtain ⟨x, rfl⟩ := (A.isAlgebraCoaction i).exists_point hμ c
  obtain ⟨z, e, f, hf⟩ := exists_hom_liesOver (A := A) x
  exact ⟨z, e, by rw [Q.q_app hf, ← hc]; rfl⟩

/-- A degeneration has the same image. -/
theorem eq_of_isDegeneration (h : IsSeparated Q.pt.hom) {K : Type u} [Field K]
    {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)} {x y : CostructuredArrow π (Over.mk b)}
    [IsIso x.hom] [IsIso y.hom] (hxy : IsDegeneration x y) :
    inv x.hom ≫ Q.q.app x.left = inv y.hom ≫ Q.q.app y.left := by
  obtain ⟨-, -, f, u, i, p, j, -, -, -, hf, hi, hu⟩ := hxy
  have hq {a b : Y} (l : a ⟶ b) : π.map l ≫ Q.q.app b = Q.q.app a :=
    (Q.q.naturality l).trans (Category.comp_id _)
  have h₁ : Q.q.app f.left = f.hom ≫ inv x.hom ≫ Q.q.app x.left := by
    have : IsDominant (π.map i.left).left :=
      ⟨(π.map i.left).left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
    refine Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated Q.pt.hom
      ((Over.w _).trans (Over.w _).symm) (π.map i.left).left ?_)
    have h₂ : π.map i.left ≫ Q.q.app f.left =
        π.map i.left ≫ f.hom ≫ inv x.hom ≫ Q.q.app x.left := by
      rw [hq, CostructuredArrow.w_assoc, ← CostructuredArrow.w p, Category.assoc,
        IsIso.hom_inv_id_assoc, hq]
    exact congrArg Over.Hom.left h₂
  rw [← hq j.left, h₁, CostructuredArrow.w_assoc, IsIso.inv_hom_id_assoc]

/-- A family over a point has a map to every chart that contains its image. -/
theorem nonempty_hom_chart [π.IsFiberedInGroupoids] (hA : A.IsAtlas) {z : Y}
    [Subsingleton (π.obj z).left] {i : ι} {s : (π.obj z).left}
    (h : (Q.q.app z).left s ∈ Set.range (Q.chartMap i)) : Nonempty (z ⟶ A.obj i) := by
  obtain ⟨j, w, g, f, hg, hs⟩ := hA.exists_hom z s
  obtain ⟨l⟩ := nonempty_hom_of_subsingleton g hs
  have h₁ : (π.map (l ≫ f) ≫ (A.base j).hom) ≫ algHomEquivSpec (A.invariants j).val ≫ Q.chart j =
      Q.q.app z := by
    rw [Category.assoc, ← Q.q_obj]
    exact (Q.q.naturality _).trans (Category.comp_id _)
  obtain ⟨w', g', f', hg', hs'⟩ := hA.exists_hom_chart (l ≫ f) s
    ((Q.mem_range_iff j i _).mp (by rwa [← h₁] at h))
  obtain ⟨l'⟩ := nonempty_hom_of_subsingleton g' hs'
  exact ⟨l' ≫ f'⟩

/-- **Objects with the same image** have maps to one chart over points on which the invariants
agree. -/
theorem exists_liesOver_of_eq [π.IsFiberedInGroupoids] (hA : A.IsAtlas) {K : Type u} [Field K]
    [Algebra k K]
    {x y : CostructuredArrow π (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))}
    [IsIso x.hom] [IsIso y.hom]
    (h : inv x.hom ≫ Q.q.app x.left = inv y.hom ≫ Q.q.app y.left) :
    ∃ (e : π.obj x.left ≅ (Spec (.of K)).asOver (Spec (.of k)))
      (e' : π.obj y.left ≅ (Spec (.of K)).asOver (Spec (.of k))) (i : ι) (f : x.left ⟶ A.obj i)
      (f' : y.left ⟶ A.obj i) (a a' : A.B i →ₐ[k] K), e.hom = x.hom ∧ e'.hom = y.hom ∧
        A.LiesOver e f a ∧ A.LiesOver e' f' a' ∧ ∀ r ∈ (A.coaction i).invariants, a r = a' r := by
  let e : π.obj x.left ≅ (Spec (.of K)).asOver (Spec (.of k)) := (asIso x.hom :)
  let e' : π.obj y.left ≅ (Spec (.of K)).asOver (Spec (.of k)) := (asIso y.hom :)
  let s : Spec (CommRingCat.of K) := (⊥ : PrimeSpectrum K)
  obtain ⟨i, hi⟩ := Q.exists_mem_range ((inv x.hom ≫ Q.q.app x.left).left s)
  have hsub {z : Y} (e : π.obj z ≅ (Spec (.of K)).asOver (Spec (.of k))) :
      Subsingleton (π.obj z).left :=
    ((Over.forget _).mapIso e).hom.homeomorph.injective.subsingleton (β := PrimeSpectrum K)
  have := hsub e
  have := hsub e'
  obtain ⟨f⟩ := Q.nonempty_hom_chart hA (s := e.inv.left s) hi
  obtain ⟨f'⟩ := Q.nonempty_hom_chart hA (s := e'.inv.left s) (h ▸ hi)
  obtain ⟨a, ha⟩ := exists_liesOver e f
  obtain ⟨a', ha'⟩ := exists_liesOver e' f'
  have haa' : a.comp (A.invariants i).val = a'.comp (A.invariants i).val := by
    have := Q.isOpenImmersion i
    have := Over.mono_of_mono_left (Q.chart i)
    refine algHomEquivSpec.injective ((cancel_mono (Q.chart i)).mp ?_)
    exact ((Iso.inv_comp_eq e).mpr (Q.q_app ha)).symm.trans
      (h.trans ((Iso.inv_comp_eq e').mpr (Q.q_app ha')))
  exact ⟨e, e', i, f, f', a, a', rfl, rfl, ha, ha', fun r hr ↦ DFunLike.congr_fun haa' ⟨r, hr⟩⟩

/-- **Objects with the same image are S-equivalent.** -/
theorem isSEquivalent_of_eq [π.IsFiberedInGroupoids] [Algebra.FiniteType k H]
    [∀ i, Algebra.FiniteType k (A.B i)] (hA : A.IsAtlas) (hμ : IsNormalizedIntegral μ)
    (hH : ∀ (K : Type u) [Field K] [Algebra k K], IsDomain (K ⊗[k] H)) {K : Type u} [Field K]
    [IsAlgClosed K] {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)}
    {x y : CostructuredArrow π (Over.mk b)} [IsIso x.hom] [IsIso y.hom]
    (h : inv x.hom ≫ Q.q.app x.left = inv y.hom ≫ Q.q.app y.left) : IsSEquivalent x y := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective b
  let _ : Algebra k K := φ.hom.toAlgebra
  have := hH K
  obtain ⟨e, e', i, f, f', a, a', he, he', ha, ha', haa'⟩ := Q.exists_liesOver_of_eq hA h
  obtain ⟨z, hz, hz'⟩ := (A.isAlgebraCoaction i).exists_isOrbitLimit hμ haa'
  obtain ⟨w, e₀, g, hg⟩ := exists_hom_liesOver z
  let W : CostructuredArrow π (Over.mk (Spec.map φ)) := .mk e₀.hom
  have hx : IsDegeneration x W := isDegeneration_of_isOrbitLimit hA he rfl ha hg hz
  have hy : IsDegeneration y W := isDegeneration_of_isOrbitLimit hA he' rfl ha' hg hz'
  exact .trans _ W _ (.rel _ _ hx) (.symm _ _ (.rel _ _ hy))

/-- **The quotient is a moduli space.** -/
theorem isModuliSpace [π.IsFiberedInGroupoids] [Algebra.FiniteType k H]
    [∀ i, Algebra.FiniteType k (A.B i)] (hA : A.IsAtlas) (hμ : IsNormalizedIntegral μ)
    (hH : ∀ (K : Type u) [Field K] [Algebra k K], IsDomain (K ⊗[k] H)) :
    IsModuliSpace (⟨Q.pt, Q.q⟩ : Cocone π) where
  nonempty_isColimit := Q.nonempty_isColimit hA hμ
  exists_lift K _ _ b p := Q.exists_lift hμ K b p
  eq_iff K _ _ b x y _ _ := by
    refine ⟨Q.isSEquivalent_of_eq hA hμ hH, fun h ↦ ?_⟩
    have h₁ := congrArg (Quot.lift
      (fun x ↦ {p : Over.mk b ⟶ Q.pt | x.hom ≫ p = Q.q.app x.left}) fun x y hxy ↦ by
        obtain ⟨_, _, -⟩ := id hxy
        ext p
        simp only [Set.mem_ofPred_eq, ← IsIso.eq_inv_comp,
          Q.eq_of_isDegeneration (Q.isSeparated hA hμ) hxy]) (Quot.eqvGen_sound h)
    exact (IsIso.eq_inv_comp _).mpr (h₁.le (IsIso.hom_inv_id_assoc x.hom (Q.q.app x.left)))

end Quotient

end AlgebraicGeometry.QuotientCharts
