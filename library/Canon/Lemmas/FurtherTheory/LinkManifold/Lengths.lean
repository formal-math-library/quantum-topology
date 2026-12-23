/-
Homotopies of maps to the link with and without a length.
-/
import Canon.FurtherTheory.OverLink
import Mathlib.Topology.Homotopy.Basic

/-!
# Homotopies with a length and homotopies over the unit interval

A morphism of framed manifolds with a map to the link carries a homotopy whose length is a function
on the manifold.  The lengths make the composition associative and change nothing else: the space of
morphisms is homotopy equivalent to that of embeddings with a homotopy over the unit interval, by
maps and homotopies that keep the embedding.

## Main definitions and results

* `FurtherTheory.LinkManifold.UnitHom`: embeddings with a homotopy over the unit interval.
* `FurtherTheory.LinkManifold.toUnit_ofUnit`, `homotopicWith_ofUnit_toUnit`: the two maps between
  this space and that of morphisms are inverse up to homotopies that keep the embedding.
-/

open CategoryTheory Topology FactorizationHomology
open scoped NNReal unitInterval

noncomputable section

namespace FurtherTheory.LinkManifold

variable {d n : ℕ}

/-- The framed embeddings of one manifold with a map to the link in another, with a homotopy over
the unit interval from the map of the first to that of the second, followed along the embedding. -/
def UnitHom (M N : LinkManifold d n) : Type :=
  {q : Emb1 M.piece N.piece × C(I × M.piece.pts, Link d n) //
    (∀ p, q.2 (0, p) = M.toLink p) ∧ ∀ p, q.2 (1, p) = N.toLink (q.1.map p)}

variable {M N : LinkManifold d n}

/-- The topology of a subspace: of embeddings and of maps of the cylinder to the link. -/
instance : TopologicalSpace (UnitHom M N) := instTopologicalSpaceSubtype

namespace Hom

/-- A morphism with another length and another parametrisation of its homotopy. -/
def reparam (f : M ⟶ N) (l : C(M.piece.pts, ℝ≥0)) (r : C(ℝ≥0 × M.piece.pts, ℝ≥0))
    (h₀ : ∀ p, r (0, p) = 0) (h₁ : ∀ t p, l p ≤ t → Hom.length f p ≤ r (t, p)) : M ⟶ N :=
  ⟨(Hom.emb f, l, (Hom.path f).comp (r.prodMk ⟨Prod.snd, continuous_snd⟩)), fun p =>
    (congrArg (fun t => Hom.path f (t, p)) (h₀ p)).trans (Hom.path_zero f p), fun t p h =>
      Hom.path_of_le f _ p (h₁ t p h)⟩

/-- The length of a morphism is continuous in the morphism and the point. -/
theorem continuous_length {A : Type*} [TopologicalSpace A] {f : A → (M ⟶ N)} (hf : Continuous f)
    {p : A → M.piece.pts} (hp : Continuous p) : Continuous fun a => Hom.length (f a) (p a) :=
  continuous_eval.comp (((continuous_fst.comp continuous_snd).comp
    (continuous_subtype_val.comp hf)).prodMk hp)

/-- The homotopy of a morphism is continuous in the morphism, the time and the point. -/
theorem continuous_path {A : Type*} [TopologicalSpace A] {f : A → (M ⟶ N)} (hf : Continuous f)
    {q : A → ℝ≥0 × M.piece.pts} (hq : Continuous q) : Continuous fun a => Hom.path (f a) (q a) :=
  continuous_eval.comp (((continuous_snd.comp continuous_snd).comp
    (continuous_subtype_val.comp hf)).prodMk hq)

/-- A new length and a new parametrisation that vary continuously give a continuous family. -/
theorem continuous_reparam {A : Type*} [TopologicalSpace A] {f : A → (M ⟶ N)} (hf : Continuous f)
    {l : A → C(M.piece.pts, ℝ≥0)} {r : A → C(ℝ≥0 × M.piece.pts, ℝ≥0)}
    (hl : Continuous fun q : A × M.piece.pts => l q.1 q.2)
    (hr : Continuous fun q : A × (ℝ≥0 × M.piece.pts) => r q.1 q.2) (h₀ : ∀ a p, r a (0, p) = 0)
    (h₁ : ∀ a t p, l a p ≤ t → Hom.length (f a) p ≤ r a (t, p)) :
    Continuous fun a => reparam (f a) (l a) (r a) (h₀ a) (h₁ a) := by
  refine Continuous.subtype_mk ((continuous_fst.comp (continuous_subtype_val.comp hf)).prodMk
    ((ContinuousMap.continuous_of_continuous_uncurry _ hl).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_))) _
  exact continuous_path (hf.comp continuous_fst) (hr.prodMk continuous_snd.snd)

end Hom

/-- The point of the unit interval at a time, which is `1` from the time `1` on. -/
def clamp : C(ℝ≥0, I) := ⟨fun t => Set.projIcc 0 1 (zero_le_one' ℝ) (t : ℝ), by fun_prop⟩

/-- The point of the unit interval at a time is the smaller of the time and `1`. -/
theorem toNNReal_clamp (t : ℝ≥0) : unitInterval.toNNReal (clamp t) = min t 1 := by
  ext
  simp [clamp, Set.projIcc, min_comm]

/-- At the time `0` the point of the unit interval is `0`. -/
theorem clamp_zero : clamp 0 = 0 := by simp [clamp]

/-- From the time `1` on the point of the unit interval is `1`. -/
theorem clamp_of_one_le {t : ℝ≥0} (h : 1 ≤ t) : clamp t = 1 :=
  Set.projIcc_of_right_le (zero_le_one' ℝ) (by exact_mod_cast h)

/-- At the time of a point of the unit interval the point is that one. -/
theorem clamp_toNNReal (s : I) : clamp (unitInterval.toNNReal s) = s := by
  simp [clamp]

/-- A homotopy over the unit interval as a homotopy of length one. -/
def ofUnit (q : UnitHom M N) : M ⟶ N :=
  ⟨(q.1.1, 1, q.1.2.comp (clamp.prodMap (.id _))), fun p => by
    change q.1.2 (clamp 0, p) = _
    rw [clamp_zero, q.2.1], fun t p h => by
    change q.1.2 (clamp t, p) = _
    rw [clamp_of_one_le h, q.2.2]⟩

/-- The homotopy of a morphism, run through in unit time. -/
def toUnit (f : M ⟶ N) : UnitHom M N :=
  ⟨(Hom.emb f, (Hom.path f).comp ⟨fun q => (unitInterval.toNNReal q.1 * Hom.length f q.2, q.2), by
    fun_prop⟩), fun p => by
      simpa using Hom.path_zero f p, fun p => by
      simpa using Hom.path_of_le f _ p le_rfl⟩

/-- The homotopy of length one depends continuously on that over the unit interval. -/
theorem continuous_ofUnit : Continuous fun q : UnitHom M N => ofUnit q := by
  have h : Continuous fun q : UnitHom M N => q.1 := continuous_subtype_val
  exact Continuous.subtype_mk (h.fst.prodMk (continuous_const.prodMk
    (ContinuousMap.continuous_precomp _ |>.comp h.snd))) _

/-- The homotopy in unit time depends continuously on the morphism. -/
theorem continuous_toUnit : Continuous fun f : M ⟶ N => toUnit f := by
  have h : Continuous fun f : M ⟶ N => f.1 := continuous_subtype_val
  refine Continuous.subtype_mk
    (h.fst.prodMk (ContinuousMap.continuous_of_continuous_uncurry _ ?_)) _
  refine Hom.continuous_path continuous_fst (Continuous.prodMk ?_ continuous_snd.snd)
  exact (unitInterval.toNNReal_continuous.comp continuous_snd.fst).mul
    (Hom.continuous_length continuous_fst continuous_snd.snd)

/-- A homotopy over the unit interval, as one of length one and run through in unit time, is the
one it was. -/
theorem toUnit_ofUnit (q : UnitHom M N) : toUnit (ofUnit q) = q := by
  refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun ⟨s, p⟩ => ?_))
  change q.1.2 (clamp (unitInterval.toNNReal s * 1), p) = _
  rw [mul_one, clamp_toNNReal]

/-- The maps of the space of morphisms to itself that keep the embedding. -/
def KeepsEmbedding (k : C(M ⟶ N, M ⟶ N)) : Prop := ∀ f, Hom.emb (k f) = Hom.emb f

section Homotopy

variable {l : I → (M ⟶ N) → C(M.piece.pts, ℝ≥0)} {r : I → (M ⟶ N) → C(ℝ≥0 × M.piece.pts, ℝ≥0)}
  (hl : Continuous fun q : (I × (M ⟶ N)) × M.piece.pts => l q.1.1 q.1.2 q.2)
  (hr : Continuous fun q : (I × (M ⟶ N)) × (ℝ≥0 × M.piece.pts) => r q.1.1 q.1.2 q.2)
  (h₀ : ∀ s f p, r s f (0, p) = 0)
  (h₁ : ∀ s f t p, l s f p ≤ t → Hom.length f p ≤ r s f (t, p))

/-- The map that gives every morphism the length and the parametrisation of a time. -/
def reparamMap (s : I) : C(M ⟶ N, M ⟶ N) :=
  ⟨fun f => Hom.reparam f (l s f) (r s f) (h₀ s f) (h₁ s f),
    Hom.continuous_reparam continuous_id
      (hl.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
      (hr.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)) _ _⟩

/-- The map at a time is determined by its lengths and its homotopies. -/
theorem reparamMap_eq {s : I} {k : C(M ⟶ N, M ⟶ N)} (hk : KeepsEmbedding k)
    (h : ∀ f p, l s f p = Hom.length (k f) p)
    (h' : ∀ f t p, Hom.path f (r s f (t, p), p) = Hom.path (k f) (t, p)) :
    reparamMap hl hr h₀ h₁ s = k :=
  ContinuousMap.ext fun f => Hom.ext (hk f).symm (ContinuousMap.ext (h f))
    (ContinuousMap.ext fun q => h' f q.1 q.2)

/-- A family of lengths and parametrisations is a homotopy that keeps the embeddings. -/
theorem homotopicWith_reparamMap : ContinuousMap.HomotopicWith (reparamMap hl hr h₀ h₁ 0)
    (reparamMap hl hr h₀ h₁ 1) KeepsEmbedding :=
  ⟨⟨⟨⟨fun q => Hom.reparam q.2 (l q.1 q.2) (r q.1 q.2) (h₀ q.1 q.2) (h₁ q.1 q.2),
    Hom.continuous_reparam (f := fun q : I × (M ⟶ N) => q.2) continuous_snd hl hr _ _⟩,
      fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩⟩

end Homotopy

/-- **The lengths of the homotopies are harmless.**  Over the space of framed embeddings the space
of morphisms is homotopy equivalent to that of embeddings with a homotopy over the unit
interval. -/
theorem homotopicWith_ofUnit_toUnit (M N : LinkManifold d n) :
    ContinuousMap.HomotopicWith (.id (M ⟶ N))
      ((⟨ofUnit, continuous_ofUnit⟩ : C(UnitHom M N, M ⟶ N)).comp ⟨toUnit, continuous_toUnit⟩)
      KeepsEmbedding := by
  have hf : Continuous fun q : (I × (M ⟶ N)) × M.piece.pts => Hom.length q.1.2 q.2 :=
    Hom.continuous_length continuous_fst.snd continuous_snd
  have hf' : Continuous fun q : (I × (M ⟶ N)) × (ℝ≥0 × M.piece.pts) => Hom.length q.1.2 q.2.2 :=
    Hom.continuous_length continuous_fst.snd continuous_snd.snd
  have hs {Z : Type} [TopologicalSpace Z] : Continuous fun q : (I × (M ⟶ N)) × Z =>
      unitInterval.toNNReal q.1.1 := unitInterval.toNNReal_continuous.comp continuous_fst.fst
  have hs' {Z : Type} [TopologicalSpace Z] : Continuous fun q : (I × (M ⟶ N)) × Z =>
      unitInterval.toNNReal (unitInterval.symm q.1.1) :=
    unitInterval.toNNReal_continuous.comp (unitInterval.continuous_symm.comp continuous_fst.fst)
  have h₁ := homotopicWith_reparamMap (M := M) (N := N)
    (l := fun s f => Hom.length f ⊔ .const _ (unitInterval.toNNReal s))
    (r := fun _ _ => ⟨Prod.fst, continuous_fst⟩) (hf.max hs) continuous_snd.fst (fun _ _ _ => rfl)
    fun _ _ _ _ h => le_sup_left.trans h
  have h₂ := homotopicWith_reparamMap (M := M) (N := N)
    (l := fun _ f => Hom.length f ⊔ 1)
    (r := fun s f => ⟨fun q => unitInterval.toNNReal (unitInterval.symm s) * q.1 +
      unitInterval.toNNReal s * (min q.1 1 * Hom.length f q.2), by fun_prop⟩)
    (hf.max continuous_const)
    ((hs'.mul continuous_snd.fst).add (hs.mul ((continuous_snd.fst.min continuous_const).mul hf')))
    (fun _ _ _ => by simp) fun s f t p h => by
      have h₁ : Hom.length f p ≤ t := le_sup_left.trans h
      have h₂ : 1 ≤ t := le_sup_right.trans h
      change _ ≤ _ * t + _ * (min t 1 * _)
      rw [min_eq_right h₂, one_mul]
      calc Hom.length f p = (unitInterval.toNNReal (unitInterval.symm s) +
            unitInterval.toNNReal s) * Hom.length f p := by
              rw [unitInterval.toNNReal_symm_add_toNNReal, one_mul]
        _ ≤ _ := by rw [add_mul]; gcongr
  have h₃ := homotopicWith_reparamMap (M := M) (N := N)
    (l := fun s f => (.const _ (unitInterval.toNNReal (unitInterval.symm s)) * Hom.length f) ⊔ 1)
    (r := fun _ f => ⟨fun q => min q.1 1 * Hom.length f q.2, by fun_prop⟩)
    ((hs'.mul hf).max continuous_const) ((continuous_snd.fst.min continuous_const).mul hf')
    (fun _ _ _ => by simp) fun s f t p h => by
      have h₂ : 1 ≤ t := le_sup_right.trans h
      change _ ≤ min t 1 * _
      rw [min_eq_right h₂, one_mul]
  rw [reparamMap_eq (k := .id _) _ _ _ _ (fun _ => rfl) (fun f p => by simp) fun _ _ _ => rfl] at h₁
  refine h₁.trans ?_
  convert h₂.trans ?_ using 1
  · exact reparamMap_eq _ _ _ _ (fun _ => rfl) (fun f p => by rfl) fun f t p => by
      refine congrArg (fun t => Hom.path f (t, p)) ?_
      simp
  convert h₃ using 1
  · exact reparamMap_eq _ _ _ _ (fun _ => rfl) (fun f p => by
      change _ = unitInterval.toNNReal (unitInterval.symm 0) * Hom.length f p ⊔ 1
      simp) fun f t p => by
      refine congrArg (fun t => Hom.path f (t, p)) ?_
      simp
  · refine (reparamMap_eq _ _ _ _ (fun _ => rfl) (fun f p => ?_) fun f t p => ?_).symm
    · change unitInterval.toNNReal (unitInterval.symm 1) * Hom.length f p ⊔ 1 = 1
      simp
    · exact congrArg (fun t => Hom.path f (t * Hom.length f p, p)) (toNNReal_clamp t).symm

end FurtherTheory.LinkManifold
