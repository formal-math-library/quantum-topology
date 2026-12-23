import Canon.Lemmas.Links2.Proofs.EmbeddingSpace.HalfPlane
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.FramedDiscs
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.InertIndex
import Canon.Published2.EmbeddingCategory.LittleDiscs

/-!
# Embeddings of half planes in half planes

In the proofs a morphism from `m` to `n` half planes drops some of the `m` half planes and embeds
the others in the `n` ones, with the right orientation.  A half plane is an open disc, by the Cayley
transform.  So these are the morphisms of the official category of embeddings of discs in which all
the embeddings preserve the orientation, with the same topology, the same composition and the same
inert morphisms, and the ones made of round discs are the official ones.

## Main definitions

* `Published2.Links.HalfPlane.toHom`: a morphism of half planes as a morphism of discs.
* `Published2.Links.HalfPlane.homeomorph`: the spaces of morphisms agree, when the official ones are
  taken for the operad of the embeddings that preserve the orientation.
* `Published2.Links.HalfPlane.realOperation`: a little discs operation of the complex plane in real
  coordinates.

## Main results

* `Published2.Links.HalfPlane.isEmbedding_toHom`, `Published2.Links.HalfPlane.range_toHom`: the
  morphisms of half planes are the official morphisms whose embeddings preserve the orientation.
* `Published2.Links.HalfPlane.toHom_comp`: the compositions agree.
* `Published2.Links.HalfPlane.toHom_inert`: the inert morphisms agree.
* `Published2.Links.HalfPlane.toHom_ofConfig`: the morphisms made of round discs agree.
-/

open Canon FactorizationHomology.Bridge.HalfPlane InfinityCat Operad Published2.LittleDiscs Topology
open Published2.Links.EmbeddingSpace

noncomputable section

namespace Published2.Links.HalfPlane

variable {l m n : ℕ}

/-- **Embeddings of half planes.**  The space of the morphisms from `m` to `n` half planes is the
space of the maps of pointed sets with, for every half plane of the target, an embedding of discs
that preserves the orientation. -/
def homeomorph (m n : ℕ) : Mor m n ≃ₜ Σ p : FinPtd.of.{0} m ⟶ FinPtd.of.{0} n, ∀ j : Fin n,
    EmbeddingSpace {i : Fin m // p i = some j} discOrientation discOrientation where
  toEquiv := Equiv.sigmaCongrRight fun _ => Equiv.piCongrRight fun _ =>
    (halfPlaneHomeomorph _).toEquiv
  continuous_toFun := continuous_sigma fun _ => continuous_sigmaMk.comp <|
    continuous_pi fun j => (halfPlaneHomeomorph _).continuous.comp (continuous_apply j)
  continuous_invFun := continuous_sigma fun _ => continuous_sigmaMk.comp <|
    continuous_pi fun j => (halfPlaneHomeomorph _).symm.continuous.comp (continuous_apply j)

/-- A family of discs in the half plane as an open embedding of discs in the disc. -/
def toEmbedding {K : Type} [TopologicalSpace K] (e : Emb K) :
    {e : C(K × unitDisc, unitDisc) // IsOpenEmbedding e} :=
  ⟨(halfPlaneHomeomorph K e).1, (halfPlaneHomeomorph K e).2.1⟩

/-- The space of the families of discs in the half plane is a subspace of the space of open
embeddings. -/
theorem isEmbedding_toEmbedding {K : Type} [TopologicalSpace K] :
    IsEmbedding (toEmbedding (K := K)) := by
  have h : IsEmbedding fun e : Emb K => (halfPlaneHomeomorph K e).1 :=
    IsEmbedding.comp .subtypeVal (halfPlaneHomeomorph K).isEmbedding
  exact .of_comp (h.continuous.subtype_mk _) continuous_subtype_val h

/-- A morphism from `m` to `n` half planes as a morphism in the official category of embeddings of
discs, from the pointed set with `m` elements besides the base point to the one with `n`. -/
def toHom (f : Mor m n) : EmbeddingCategory.Hom unitDisc (FinPtd.of.{0} m) (FinPtd.of.{0} n) :=
  ⟨f.1, fun j => toEmbedding (f.2 j)⟩

/-- The space of the morphisms of half planes is a subspace of the official space of morphisms. -/
theorem isEmbedding_toHom (m n : ℕ) : IsEmbedding (toHom (m := m) (n := n)) :=
  (isEmbedding_sigmaMap (τ := fun p : Fin m → Option (Fin n) => ∀ j : Fin n,
    {e : C({i // p i = some j} × unitDisc, unitDisc) // IsOpenEmbedding e}) (f₁ := id)
    Function.injective_id).2 fun _ => .piMap fun _ => isEmbedding_toEmbedding

/-- **The image.**  The morphisms of half planes are the official morphisms in which all the
embeddings preserve the orientation. -/
theorem range_toHom (m n : ℕ) : Set.range (toHom (m := m) (n := n)) =
    {f | ∀ j, IsOrientedEmbedding discOrientation discOrientation (f.2 j).1} := by
  ext f
  constructor
  · rintro ⟨f, rfl⟩ j
    exact (halfPlaneHomeomorph _ (f.2 j)).2
  · intro h
    refine ⟨⟨f.1, fun j => (halfPlaneHomeomorph _).symm ⟨(f.2 j).1, h j⟩⟩, ?_⟩
    refine congrArg (Sigma.mk f.1) (funext fun j => Subtype.ext ?_)
    exact congrArg (fun e : EmbeddingSpace _ discOrientation discOrientation => e.1)
      ((halfPlaneHomeomorph _).apply_symm_apply ⟨(f.2 j).1, h j⟩)

/-- The open unit disc is locally compact. -/
instance : LocallyCompactSpace unitDisc :=
  unitDisc.2.locallyCompactSpace

/-- **Composition.**  The composite of two morphisms of half planes is the official one. -/
theorem toHom_comp (f : Mor l m) (g : Mor m n) :
    toHom (f.comp g) = EmbeddingCategory.comp (toHom f, toHom g) := by
  have h (k : Fin n) (q q' : Σ j : {j // g.1 j = some k}, {i // f.1 i = some j.1})
      (hq : q.2.1 = q'.2.1) : q = q' := by
    obtain ⟨⟨j, hj⟩, i, hi⟩ := q
    obtain ⟨⟨j', hj'⟩, i', hi'⟩ := q'
    obtain rfl : i = i' := hq
    obtain rfl : j = j' := Option.some.inj (hi.symm.trans hi')
    rfl
  refine congrArg (Sigma.mk _) (funext fun k => Subtype.ext (ContinuousMap.ext fun x => ?_))
  refine (congrArg (fun e => e.1 (Mor.mid f.1 g.1 k x.1, x.2))
    (halfPlaneHomeomorph_substitute (g.2 k) fun j => f.2 j.1)).trans ?_
  exact congrArg (fun q => (EmbeddingSpace.substitute (halfPlaneHomeomorph _ (g.2 k),
    fun j : {j // g.1 j = some k} => halfPlaneHomeomorph _ (f.2 j.1))).1 (q, x.2)) (h k _ _ rfl)

/-- **Inert morphisms.**  The morphism that keeps chosen half planes whole is the official inert
one. -/
theorem toHom_inert (p : Fin m → Option (Fin n)) (h : Mor.IsInert p) :
    toHom (Mor.inert p h) = EmbeddingCategory.inert (m := FinPtd.of m) (n := FinPtd.of n) p
      ((FactorizationHomology.isInert_halfPlane_iff p).1 h) := by
  refine congrArg (Sigma.mk _) (funext fun k => Subtype.ext (ContinuousMap.ext fun x => ?_))
  change realDisc (toDisc (toDisc.symm (realDisc.symm x.2))) = x.2
  simp

/-- The rotations of the complex plane in real coordinates. -/
def realRotation : Circle →* (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) where
  toFun a := (Complex.orthonormalBasisOneI.repr.symm.trans (rotation a)).trans
    Complex.orthonormalBasisOneI.repr
  map_one' := by ext1 x; simp
  map_mul' a b := by ext1 x; simp

/-- A little disc of the complex plane in real coordinates. -/
def realDisk (d : LittleDisk ℂ) : LittleDisk (EuclideanSpace ℝ (Fin 2)) where
  radius := d.radius
  centre := Complex.orthonormalBasisOneI.repr d.centre
  radius_pos := d.radius_pos
  radius_add_norm_le := by rw [LinearIsometryEquiv.norm_map]; exact d.radius_add_norm_le
  radius_eq_one h := absurd h (not_subsingleton _)

/-- A little discs operation of the complex plane in real coordinates. -/
def realOperation {G S T : Type*} (c : Operation ℂ G S T) :
    Operation (EuclideanSpace ℝ (Fin 2)) G S T where
  slot s := (c.slot s).map fun x => (x.1, realDisk x.2.1, x.2.2)
  apart s s' t d d' hs h h' := by
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h h'
    obtain ⟨⟨t, x⟩, hx, rfl, rfl⟩ := h
    obtain ⟨⟨t', x'⟩, hx', ht, rfl⟩ := h'
    obtain rfl : t' = t := ht
    have := (LittleDisk.apart_iff _ _).1 (c.apart _ _ _ x x' hs hx hx')
    rw [LittleDisk.apart_iff]
    simpa only [realDisk, ← map_sub, LinearIsometryEquiv.norm_map] using this

/-- **Round discs.**  The morphism of half planes given by a configuration of round discs is the
official embedding given by the same little discs with their frames. -/
theorem toHom_ofConfig (c : DiscConfiguration m n) :
    toHom (Mor.ofConfig c) = EmbeddingCategory.ofLittleDiscs (m := FinPtd.of m) (n := FinPtd.of n)
      realRotation (realOperation (FramedDiscs.homeomorph m n c).1) := by
  refine congrArg (Sigma.mk _) (funext fun k => Subtype.ext (ContinuousMap.ext fun x =>
    Subtype.ext ?_))
  refine (congrArg (fun y : PlaneDisc => Complex.orthonormalBasisOneI.repr (y : ℂ))
    ((toDisc.apply_symm_apply _).trans
      (congrArg Prod.snd (FramedDiscs.toFun_eq c x.1 (realDisc.symm x.2))))).trans ?_
  exact (map_add Complex.orthonormalBasisOneI.repr _ _).trans
    (congrArg (· + _) (map_smul Complex.orthonormalBasisOneI.repr _ _))

end Published2.Links.HalfPlane

end
