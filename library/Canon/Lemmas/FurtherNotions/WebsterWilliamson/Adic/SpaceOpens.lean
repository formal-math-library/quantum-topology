import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.Codimension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.StratumSupport
import Canon.StatementNotions.WebsterWilliamson.Adic.Perverse
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Open subsets of a variety and open subspaces of its functor of points

Let a scheme represent the space of a quotient stack. The points of the scheme outside an open
substack form a closed subset. Every closed subset arises from an open subspace, and inclusions,
intersections and irreducible complements correspond to each other.

## Main results

* `FurtherNotions.WebsterWilliamson.isClosed_complement`,
  `FurtherNotions.WebsterWilliamson.exists_complement_eq`: the correspondence.
* `FurtherNotions.WebsterWilliamson.openPart_le_iff`,
  `FurtherNotions.WebsterWilliamson.openPart_inf_le_iff`: inclusions and intersections.
* `FurtherNotions.WebsterWilliamson.isIrreducibleComplement_iff`: irreducible complements.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [CommRing k] {S : QuotientStack k} {X : Over (Spec (.of k))}
  (e : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X)

/-- The map from the spectrum of an algebra to the scheme that a point of the space gives. -/
def schemePoint {A : Type} [CommRing A] [Algebra k A] (y : S.Points A) (p : PrimeSpectrum A) :
    X.left :=
  (e.hom.app (.of k A) y).left p

/-- The point over the spectrum of an algebra that the image of a point gives. -/
theorem app_mapPoint {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (y : S.Points A) : e.hom.app (.of k B) (mapPoint f y) =
      (algSpec (.of k)).map (CommAlgCat.ofHom f).op ≫ (e.hom.app (.of k A) y : _ ⟶ X) :=
  congr($(e.hom.naturality (CommAlgCat.ofHom f)) y)

/-- The map that the image of a point gives. -/
theorem schemePoint_mapPoint {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (y : S.Points A) (p : PrimeSpectrum B) :
    schemePoint e (mapPoint f y) p = schemePoint e y (PrimeSpectrum.comap f.toRingHom p) := by
  rw [schemePoint, app_mapPoint]
  rfl

/-- Two points that give the same point of the scheme agree over a nonzero algebra. -/
theorem exists_mapPoint_eq {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {y : S.Points A} {z : S.Points B} {p : PrimeSpectrum A} {q : PrimeSpectrum B}
    (h : schemePoint e y p = schemePoint e z q) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra k C) (_ : Nontrivial C) (a : A →ₐ[k] C)
      (b : B →ₐ[k] C), mapPoint a y = mapPoint b z := by
  let f : (algSpec (.of k)).obj (op (.of k A)) ⟶ X := e.hom.app (.of k A) y
  let g : (algSpec (.of k)).obj (op (.of k B)) ⟶ X := e.hom.app (.of k B) z
  obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f.left) (g := g.left) p q h
  let 𝒰 := (pullback f.left g.left).affineCover
  obtain ⟨i, v, -⟩ := 𝒰.exists_eq w
  let W : Over (Spec (.of k)) := Over.mk (𝒰.f i ≫ pullback.fst _ _ ≫ f.left ≫ X.hom)
  obtain ⟨⟨C⟩, ⟨j⟩⟩ := essImage_algSpec.2 (inferInstanceAs (IsAffine (𝒰.X i)) : IsAffine W.left)
  have hv : Nontrivial C := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨j.inv.left v⟩
  let a₁ : W ⟶ (algSpec (.of k)).obj (op (.of k A)) := Over.homMk (𝒰.f i ≫ pullback.fst _ _) (by
    rw [← Over.w f, Category.assoc]
    rfl)
  let b₁ : W ⟶ (algSpec (.of k)).obj (op (.of k B)) := Over.homMk (𝒰.f i ≫ pullback.snd _ _) (by
    rw [← Over.w g, Category.assoc, ← pullback.condition_assoc]
    rfl)
  have hab : a₁ ≫ f = b₁ ≫ g := Over.OverMorphism.ext (by
    simp [a₁, b₁, pullback.condition])
  obtain ⟨a, ha⟩ := (algSpec.fullyFaithful (R := .of k)).map_surjective (j.hom ≫ a₁)
  obtain ⟨b, hb⟩ := (algSpec.fullyFaithful (R := .of k)).map_surjective (j.hom ≫ b₁)
  refine ⟨C, inferInstance, inferInstance, hv, a.unop.hom, b.unop.hom, ?_⟩
  refine (e.app (.of k C)).toEquiv.injective ((app_mapPoint e _ _).trans
    (Eq.trans ?_ (app_mapPoint e _ _).symm))
  change (algSpec (.of k)).map a ≫ f = (algSpec (.of k)).map b ≫ g
  rw [ha, hb, Category.assoc, Category.assoc, hab]

/-- Every point of the scheme has an open neighbourhood that a point of the space gives. -/
theorem exists_isOpenEmbedding_schemePoint (x : X.left) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (y : S.Points B),
      Topology.IsOpenEmbedding (schemePoint e y) ∧ x ∈ Set.range (schemePoint e y) := by
  let 𝒰 := X.left.affineCover
  obtain ⟨i, v, hv⟩ := 𝒰.exists_eq x
  let W : Over (Spec (.of k)) := Over.mk (𝒰.f i ≫ X.hom)
  obtain ⟨⟨B⟩, ⟨j⟩⟩ := essImage_algSpec.2 (inferInstanceAs (IsAffine (𝒰.X i)) : IsAffine W.left)
  let t : (algSpec (.of k)).obj (op B) ⟶ X := j.hom ≫ Over.homMk (𝒰.f i)
  have ht : e.hom.app B (e.inv.app B t) = t := congr($(e.inv_hom_id_app B) t)
  have hj : IsIso j.hom.left := inferInstanceAs (IsIso ((Over.forget _).map j.hom))
  have hy : schemePoint (A := B) e (e.inv.app B t) = t.left := congr(fun p ↦ ($ht).left p)
  refine ⟨B, inferInstance, inferInstance, e.inv.app B t, ?_⟩
  rw [hy]
  exact ⟨(j.hom.left ≫ 𝒰.f i).isOpenEmbedding, j.inv.left v,
    (congr(𝒰.f i (($(j.inv_hom_id)).left v))).trans hv⟩

/-- Every point of the scheme is the image of a point of the space with values in a field. -/
theorem exists_schemePoint_eq (x : X.left) : ∃ (L : Type) (_ : Field L) (_ : Algebra k L)
    (y : S.Points L), schemePoint e y ⊥ = x := by
  obtain ⟨B, _, _, y, -, P, rfl⟩ := exists_isOpenEmbedding_schemePoint e x
  have := P.2
  obtain ⟨L, _, _, g, hg⟩ := exists_ker_eq k P.asIdeal
  exact ⟨L, _, _, mapPoint g y, (schemePoint_mapPoint e g y ⊥).trans
    (congrArg _ (PrimeSpectrum.ext hg))⟩

variable {U V W : OpenPart S}

/-- A point with values in a field lies in an open substack if its image in the scheme does not lie
in the complement. -/
theorem mem_complement_iff {L : Type} [Field L] [Algebra k L] {y : S.Points L} :
    schemePoint e y ⊥ ∈ Adic.complement U e ↔ y ∉ U.1 L := by
  refine ⟨fun h hy ↦ h (.of k L) y hy ⟨_, rfl⟩, fun h A z hz ⟨q, hq⟩ ↦ h ?_⟩
  obtain ⟨C, _, _, _, a, b, hab⟩ := exists_mapPoint_eq (A := L) (B := A) e (z := z) (q := q) hq.symm
  obtain ⟨I, hI⟩ := U.2 L y
  have h₁ : I.map a = ⊤ := (hI C a).1 (hab ▸ OpenPart.map b hz)
  have h₂ : I = ⊤ := (Ideal.eq_bot_or_top I).resolve_left fun h ↦ by
    rw [h, Ideal.map_bot] at h₁
    exact bot_ne_top h₁
  have h₃ := (hI L (AlgHom.id k L)).2 (by rw [h₂, Ideal.map_top])
  rwa [mapPoint_id] at h₃

/-- The open substacks contain each other if their complements do. -/
theorem openPart_le_iff : U.1 ≤ V.1 ↔ Adic.complement V e ⊆ Adic.complement U e := by
  refine ⟨fun h x hx A y hy ↦ hx A y (h A _ _ hy), fun h A _ _ y hy ↦
    OpenPart.mem_of_forall_field fun L _ _ f ↦ by_contra fun hf ↦ ?_⟩
  exact (mem_complement_iff e).1 (h ((mem_complement_iff e).2 hf)) (OpenPart.map f hy)

/-- The complement of an intersection of open substacks is the union of the complements. -/
theorem openPart_inf_le_iff : U.1 ⊓ V.1 ≤ W.1 ↔
    Adic.complement W e ⊆ Adic.complement U e ∪ Adic.complement V e := by
  refine ⟨fun h x hx ↦ ?_, fun h A _ _ y hy ↦
    OpenPart.mem_of_forall_field fun L _ _ f ↦ by_contra fun hf ↦ ?_⟩
  · obtain ⟨L, _, _, y, rfl⟩ := exists_schemePoint_eq e x
    rw [Set.mem_union, mem_complement_iff, mem_complement_iff, ← not_and_or]
    exact fun h' ↦ (mem_complement_iff e).1 hx (h L _ _ h')
  · obtain h' | h' := h ((mem_complement_iff e).2 hf)
    exacts [(mem_complement_iff e).1 h' (OpenPart.map f hy.1),
      (mem_complement_iff e).1 h' (OpenPart.map f hy.2)]

/-- An open substack is the whole stack if its complement is empty. -/
theorem openPart_eq_top_iff : U.1 = ⊤ ↔ Adic.complement U e = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_of_forall_notMem fun x hx ↦ ?_, fun h ↦
    top_le_iff.1 fun A _ _ y _ ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦ by_contra fun hf ↦ ?_⟩
  · obtain ⟨L, _, _, y, rfl⟩ := exists_schemePoint_eq e x
    exact (mem_complement_iff e).1 hx (congrArg (fun P ↦ y ∈ P L) h ▸ trivial)
  · exact Set.notMem_empty _ (h ▸ (mem_complement_iff e).2 hf)

/-- The points outside an open substack form a closed subset of the scheme. -/
theorem isClosed_complement : IsClosed (Adic.complement U e) := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_)
  obtain ⟨B, _, _, y, hy, P, rfl⟩ := exists_isOpenEmbedding_schemePoint e x
  obtain ⟨I, hI⟩ := U.2 B y
  have key (Q : PrimeSpectrum B) :
      schemePoint e y Q ∈ Adic.complement U e ↔ Q ∈ PrimeSpectrum.zeroLocus (I : Set B) := by
    have := Q.2
    obtain ⟨L, _, _, g, hg⟩ := exists_ker_eq k Q.asIdeal
    have h₁ := mem_complement_iff (U := U) e (y := mapPoint g y)
    rw [schemePoint_mapPoint, show PrimeSpectrum.comap g.toRingHom ⊥ = Q from PrimeSpectrum.ext hg,
      hI] at h₁
    exact h₁.trans ((not_congr (map_eq_top_iff_not_le_ker g.toRingHom I)).trans
      (not_not.trans (by rw [hg]; rfl)))
  refine ⟨schemePoint e y '' (PrimeSpectrum.zeroLocus I)ᶜ, ?_,
    hy.isOpenMap _ (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl, P,
      fun h ↦ hx ((key P).2 h), rfl⟩
  rintro _ ⟨Q, hQ, rfl⟩ h
  exact hQ ((key Q).1 h)

variable [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (S.Group A)]

/-- Every closed subset of the scheme is the complement of an open subspace. -/
theorem exists_complement_eq {Z : Set X.left} (hZ : IsClosed Z) :
    ∃ U : OpenPart S, Adic.complement U e = Z := by
  refine ⟨⟨fun A _ _ ↦ ⟨{y | ∀ p, schemePoint e y p ∉ Z}, fun g y h ↦ ?_⟩, fun A _ _ y ↦ ?_⟩, ?_⟩
  · rwa [Subsingleton.elim g 1, one_smul]
  · have hc : Continuous (schemePoint e y) := (e.hom.app (.of k A) y : _ ⟶ X).left.continuous
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 (hZ.preimage hc)
    refine ⟨I, fun B _ _ f ↦ ?_⟩
    rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, Set.eq_empty_iff_forall_notMem]
    refine forall_congr' fun p ↦ not_congr ?_
    rw [schemePoint_mapPoint]
    change PrimeSpectrum.comap f.toRingHom p ∈ schemePoint e y ⁻¹' Z ↔ _
    rw [hI]
    exact Ideal.map_le_iff_le_comap.symm
  · refine Set.Subset.antisymm (fun x hx ↦ by_contra fun h ↦ ?_) fun x hx A y hy ⟨p, hp⟩ ↦
      hy p (Set.mem_of_eq_of_mem hp hx)
    obtain ⟨L, _, _, y, rfl⟩ := exists_schemePoint_eq e x
    exact hx (.of k L) y (fun p ↦ Subsingleton.elim ⊥ p ▸ h) ⟨_, rfl⟩

/-- The complement of an open subspace is irreducible in both senses. -/
theorem isIrreducibleComplement_iff :
    Adic.IsIrreducibleComplement U ↔ IsIrreducible (Adic.complement U e) := by
  rw [Adic.IsIrreducibleComplement, IsIrreducible, Set.nonempty_iff_ne_empty, Ne,
    openPart_eq_top_iff e, isPreirreducible_iff_isClosed_union_isClosed]
  refine and_congr_right fun _ ↦ ⟨fun h Z Z' hZ hZ' ↦ ?_, fun h V W ↦ ?_⟩
  · obtain ⟨V, rfl⟩ := exists_complement_eq e hZ
    obtain ⟨W, rfl⟩ := exists_complement_eq e hZ'
    rw [← openPart_inf_le_iff, ← openPart_le_iff, ← openPart_le_iff]
    exact h V W
  · rw [openPart_inf_le_iff e, openPart_le_iff e, openPart_le_iff e]
    exact h _ _ (isClosed_complement e) (isClosed_complement e)

end FurtherNotions.WebsterWilliamson
