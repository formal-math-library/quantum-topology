/-
Homeomorphisms acting on blob complexes in dimension 0.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.PointBlobs
import Canon.Lemmas.StatementNotions.SignedTuples.Maps

/-!
# Homeomorphisms act on the blob complex in dimension 0

A homeomorphism of manifolds of dimension `0` carries the blobs, the fields and their labels along.

## Main definitions

* `FurtherProofs.BlobAction.PointRelations.push U e`: the chain map of a homeomorphism.

## Main results

* `FurtherProofs.BlobAction.PointRelations.push_refl`,
  `FurtherProofs.BlobAction.PointRelations.push_trans`: functoriality.
-/

open Set PLBlob Opposite
open scoped TensorProduct

universe w

noncomputable section

namespace FurtherProofs.BlobAction.PointRelations

/-- The images of a field and of its restriction under corresponding homeomorphisms. -/
theorem restricts_map_map {n k : ℕ} {S : SystemOfFields n} {A B A' B' : Manifold k} {i : A → B}
    {j : A' → B'} (e : A.Homeo A') (f : B.Homeo B') (h : ∀ a, j (e a) = f (i a)) {x : S.Field B}
    {y : S.Field A} (hx : S.Restricts i x y) : S.Restricts j (S.map f x) (S.map e y) := by
  have h₁ := S.restricts_comp (S.restricts_map f x) (S.restricts_comp hx (S.restricts_map_symm e y))
  have h₂ : f ∘ i ∘ e.symm = j :=
    funext fun a => (h _).symm.trans (congrArg j (e.apply_symm_apply a))
  rwa [h₂] at h₁

variable {S : SystemOfFields 0} {K : Type w} [CommRing K] (U : PointRelations S K)
  {X Y Z : Manifold 0}

/-! ### Images of labels -/

section

variable (e : X.Homeo Z) {x : X} {z : Z}

theorem mem_singleton_iff_apply (h : e x = z) (y : X) :
    y ∈ ({x} : Set X) ↔ e y ∈ ({z} : Set Z) := by
  subst h
  exact (EquivLike.injective e).eq_iff.symm

/-- The image of a local relation at a point. -/
def relMap (h : e x = z) : U.relAt x →ₗ[K] U.relAt z :=
  (Finsupp.lmapDomain K K (S.map (pointsHomeo e (mem_singleton_iff_apply e h)))).restrict
    fun u hu => (U.map_rel (isBall_points_singleton x) (isBall_points_singleton z)
      (pointsHomeo e (mem_singleton_iff_apply e h))).le ⟨u, hu, rfl⟩

variable {Q : Finset X} {Q' : Finset Z}

theorem relMap_congr (u : ∀ q : Q, U.relAt q.1) {q q' : Q} (h : q = q') (hq : e q.1 = z)
    (hq' : e q'.1 = z) : U.relMap e hq (u q) = U.relMap e hq' (u q') := by
  subst h
  rfl

/-- The bijection of the blobs. -/
def blobEquiv (hQ : ∀ x, x ∈ Q ↔ e x ∈ Q') : Q ≃ Q' := e.toHomeomorph.toEquiv.subtypeEquiv hQ

theorem apply_blobEquiv_symm (hQ : ∀ x, x ∈ Q ↔ e x ∈ Q') (q : Q') :
    e ((blobEquiv e hQ).symm q).1 = q.1 :=
  congr_arg Subtype.val ((blobEquiv e hQ).apply_symm_apply q)

/-- The images of the labels of all blobs. -/
def tensorMap (hQ : ∀ x, x ∈ Q ↔ e x ∈ Q') :
    (⨂[K] q : Q, U.relAt q.1) →ₗ[K] ⨂[K] q : Q', U.relAt q.1 :=
  PiTensorProduct.map (fun q => U.relMap e (apply_blobEquiv_symm e hQ q)) ∘ₗ
    (PiTensorProduct.reindex K (fun q : Q => U.relAt q.1) (blobEquiv e hQ)).toLinearMap

theorem tensorMap_tprod (hQ : ∀ x, x ∈ Q ↔ e x ∈ Q') (u : ∀ q : Q, U.relAt q.1) :
    U.tensorMap e hQ (PiTensorProduct.tprod K u) = PiTensorProduct.tprod K fun q =>
      U.relMap e (apply_blobEquiv_symm e hQ q) (u ((blobEquiv e hQ).symm q)) := by
  rw [tensorMap, LinearMap.comp_apply, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod,
    PiTensorProduct.map_tprod]

theorem mem_compl_iff_apply (hQ : ∀ x, x ∈ Q ↔ e x ∈ Q') (x : X) :
    x ∈ (Q : Set X)ᶜ ↔ e x ∈ (Q' : Set Z)ᶜ :=
  not_congr (hQ x)

/-- The image of a labelled diagram. -/
def mapLabels (hQ : ∀ x, x ∈ Q ↔ e x ∈ Q') : U.Labels Q →ₗ[K] U.Labels Q' :=
  Finsupp.lsum K fun s => Finsupp.lsingle (S.map (pointsHomeo e (mem_compl_iff_apply e hQ)) s) ∘ₗ
    U.tensorMap e hQ

theorem mapLabels_single (hQ : ∀ x, x ∈ Q ↔ e x ∈ Q') (s t) :
    U.mapLabels e hQ (Finsupp.single s t) =
      Finsupp.single (S.map (pointsHomeo e (mem_compl_iff_apply e hQ)) s) (U.tensorMap e hQ t) := by
  rw [mapLabels, Finsupp.lsum_single]
  rfl

end

/-! ### Images and forgetting a blob -/

section

variable (e : X.Homeo Z) {P Q : Finset X} {P' Q' : Finset Z} {a : X} (ha : a ∉ P)
  (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P) {a' : Z} (he : e a = a') (ha' : a' ∉ P')
  (hQ' : ∀ b, b ∈ Q' ↔ b = a' ∨ b ∈ P') (hP : ∀ x, x ∈ P ↔ e x ∈ P') (h : ∀ x, x ∈ Q ↔ e x ∈ Q')

theorem map_glueField (s : S.Field (points (Q : Set X)ᶜ)) (f : S.Field (points {a})) :
    S.map (pointsHomeo e (mem_compl_iff_apply e hP)) (glueField S ha hQ s f) =
      glueField S ha' hQ' (S.map (pointsHomeo e (mem_compl_iff_apply e h)) s)
        (S.map (pointsHomeo e (mem_singleton_iff_apply e he)) f) := by
  obtain ⟨h₁, h₂⟩ := restricts_glueField ha hQ s f
  exact eq_glueField ha' hQ' (restricts_map_map _ _ (fun _ => by rfl) h₁)
    (restricts_map_map _ _ (fun _ => by rfl) h₂)

include he in
theorem mapLabels_forget (x : U.Labels Q) :
    U.mapLabels e hP (U.forget ha hQ x) = U.forget ha' hQ' (U.mapLabels e h x) := by
  refine LinearMap.congr_fun (f := U.mapLabels e hP ∘ₗ U.forget ha hQ)
    (g := U.forget ha' hQ' ∘ₗ U.mapLabels e h)
    (Finsupp.lhom_ext' fun s => PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)) x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    forget_single, map_finsuppSum, map_smul, mapLabels_single, tensorMap_tprod]
  have h₁ : U.relMap e (apply_blobEquiv_symm e h ⟨a', (hQ' a').2 (.inl rfl)⟩)
      (u ((blobEquiv e h).symm ⟨a', (hQ' a').2 (.inl rfl)⟩)) =
        U.relMap e he (u ⟨a, (hQ a).2 (.inl rfl)⟩) :=
    U.relMap_congr e u ((blobEquiv e h).symm_apply_eq.2 (Subtype.ext he.symm)) _ _
  have h₂ : (U.relMap e he (u ⟨a, (hQ a).2 (.inl rfl)⟩)).1 = Finsupp.mapDomain
    (S.map (pointsHomeo e (mem_singleton_iff_apply e he))) (u ⟨a, (hQ a).2 (.inl rfl)⟩).1 := rfl
  rw [h₁, h₂, Finsupp.sum_mapDomain_index]
  · refine Finsupp.sum_congr fun f _ => ?_
    rw [map_glueField e ha hQ he ha' hQ' hP h]
    rfl
  · exact fun _ => zero_smul _ _
  · exact fun _ _ _ => add_smul _ _ _

end

/-! ### The chain map -/

open CategoryTheory PLBlob.SignedTuples

theorem res_labels {P Q : Finset X} {a : X} (ha : a ∉ P) (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P)
    (h : P ⊆ Q) : res (U.labels X) h = U.forget ha hQ :=
  congrArg ModuleCat.Hom.hom (FinsetFunctor.functor_map _ ha hQ (homOfLE h).op)

section

variable (e : X.Homeo Z)

/-- A homeomorphism as an embedding of the blobs. -/
abbrev blobEmbedding : X ↪ Z := e.toHomeomorph.toEquiv.toEmbedding

theorem mem_iff_apply_mem_map (Q : Finset X) (x : X) : x ∈ Q ↔ e x ∈ Q.map (blobEmbedding e) :=
  (Finset.mem_map' (blobEmbedding e)).symm

theorem mapLabels_res {P Q : Finset X} (h : P ⊆ Q) (x : U.labelModule Q) :
    U.mapLabels e (mem_iff_apply_mem_map e P) (res (U.labels X) h x) =
      res (U.labels Z) (Finset.map_subset_map.2 h)
        (U.mapLabels e (mem_iff_apply_mem_map e Q) x) := by
  refine res_comm_of_forget (V := U.labels X) (W := U.labels Z)
    (J := fun Q => Q.map (blobEmbedding e)) (fun h => Finset.map_subset_map.2 h)
    (τ := fun Q => U.mapLabels e (mem_iff_apply_mem_map e Q)) (fun {Q P a} ha hQ h x => ?_) h x
  have ha' : e a ∉ P.map (blobEmbedding e) := fun h => ha ((mem_iff_apply_mem_map e P a).2 h)
  have hQ' (b : Z) : b ∈ Q.map (blobEmbedding e) ↔ b = e a ∨ b ∈ P.map (blobEmbedding e) := by
    obtain ⟨b, rfl⟩ := EquivLike.surjective e b
    rw [← mem_iff_apply_mem_map, ← mem_iff_apply_mem_map, hQ, (EquivLike.injective e).eq_iff]
  rw [U.res_labels ha hQ, U.res_labels ha' hQ']
  exact U.mapLabels_forget e ha hQ rfl ha' hQ' _ _ x

/-- The **chain map of a homeomorphism**: it carries the blobs, the fields and their labels
along. -/
def push : U.blobComplex X ⟶ U.blobComplex Z :=
  SignedTuples.map (V := U.labels X) (W := U.labels Z) (φ := blobEmbedding e)
    (τ := fun Q => U.mapLabels e (mem_iff_apply_mem_map e Q)) fun h x => U.mapLabels_res e h x

theorem push_gen {m : ℕ} (B : Fin m ↪ X) {Q : Finset X} (h : entries B ⊆ Q) (x : U.labelModule Q) :
    ((U.push e).f m).hom (gen (U.labels X) B h x) =
      gen (U.labels Z) (B.trans (blobEmbedding e)) (entries_trans_subset h)
        (U.mapLabels e (mem_iff_apply_mem_map e Q) x) :=
  SignedTuples.map_gen (V := U.labels X) (W := U.labels Z) (φ := blobEmbedding e)
    (τ := fun Q => U.mapLabels e (mem_iff_apply_mem_map e Q)) (fun h x => U.mapLabels_res e h x)
    B h x

/-- The set that is named as the image of the set of blobs does not matter. -/
theorem gen_mapLabels {Q : Finset X} {Q₁ Q₂ : Finset Z} (h₁ : ∀ x, x ∈ Q ↔ e x ∈ Q₁)
    (h₂ : ∀ x, x ∈ Q ↔ e x ∈ Q₂) {m : ℕ} (B : Fin m ↪ Z) (hB₁ : entries B ⊆ Q₁)
    (hB₂ : entries B ⊆ Q₂) (x : U.Labels Q) :
    gen (U.labels Z) B hB₁ (U.mapLabels e h₁ x) = gen (U.labels Z) B hB₂ (U.mapLabels e h₂ x) := by
  obtain rfl : Q₁ = Q₂ := Finset.ext fun z => by
    obtain ⟨x, rfl⟩ := EquivLike.surjective e z
    rw [← h₁, h₂]
  rfl

end

/-! ### Functoriality -/

theorem relMap_relMap (e : X.Homeo Y) (e' : Y.Homeo Z) {x : X} {y : Y} {z : Z} (h : e x = y)
    (h' : e' y = z) (h'' : e.trans e' x = z) (u : U.relAt x) :
    U.relMap e' h' (U.relMap e h u) = U.relMap (e.trans e') h'' u :=
  Subtype.ext <| (Finsupp.mapDomain_comp).symm.trans <|
    congrArg (Finsupp.mapDomain · u.1) (funext fun f => (S.map_trans _ _ f).symm)

theorem relMap_refl {x : X} (h : PLHomeo.refl _ x = x) (u : U.relAt x) :
    U.relMap (.refl _) h u = u :=
  Subtype.ext <| (congrArg (Finsupp.mapDomain · u.1) (funext fun f => S.map_refl f)).trans
    Finsupp.mapDomain_id

theorem mapLabels_mapLabels (e : X.Homeo Y) (e' : Y.Homeo Z) {Q : Finset X} {Q' : Finset Y}
    {Q'' : Finset Z} (h : ∀ x, x ∈ Q ↔ e x ∈ Q') (h' : ∀ x, x ∈ Q' ↔ e' x ∈ Q'')
    (h'' : ∀ x, x ∈ Q ↔ e.trans e' x ∈ Q'') (x : U.Labels Q) :
    U.mapLabels e' h' (U.mapLabels e h x) = U.mapLabels (e.trans e') h'' x := by
  refine LinearMap.congr_fun (f := U.mapLabels e' h' ∘ₗ U.mapLabels e h)
    (g := U.mapLabels (e.trans e') h'')
    (Finsupp.lhom_ext' fun s => PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)) x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    mapLabels_single, tensorMap_tprod]
  rw [← S.map_trans]
  exact congrArg₂ Finsupp.single rfl (congrArg _ (funext fun q => U.relMap_relMap ..))

theorem mapLabels_refl {Q : Finset X} (h : ∀ x, x ∈ Q ↔ PLHomeo.refl _ x ∈ Q) (x : U.Labels Q) :
    U.mapLabels (.refl _) h x = x := by
  refine LinearMap.congr_fun (f := U.mapLabels (.refl _) h) (g := .id)
    (Finsupp.lhom_ext' fun s => PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)) x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    mapLabels_single, tensorMap_tprod, LinearMap.id_apply]
  exact congrArg₂ Finsupp.single (S.map_refl s) (congrArg _ (funext fun q => U.relMap_refl ..))

/-- The chain map of a composite. -/
theorem push_trans (e : X.Homeo Y) (e' : Y.Homeo Z) :
    U.push (e.trans e') = U.push e ≫ U.push e' := by
  refine HomologicalComplex.hom_ext _ _ fun m => ModuleCat.hom_ext (hom_ext fun B x => ?_)
  refine (U.push_gen (e.trans e') B subset_rfl x).trans (Eq.trans ?_
    ((U.push_gen e' (B.trans (blobEmbedding e)) (entries_trans_subset subset_rfl)
      (U.mapLabels e (mem_iff_apply_mem_map e _) x)).symm.trans
        (congrArg _ (U.push_gen e B subset_rfl x).symm)))
  exact (U.gen_mapLabels (e.trans e') _
    (fun y => (mem_iff_apply_mem_map e _ y).trans (mem_iff_apply_mem_map e' _ _)) _ _ _ x).trans
      (congrArg _ (U.mapLabels_mapLabels e e' _ _ _ x).symm)

/-- The chain map of the identity. -/
theorem push_refl : U.push (.refl _ : X.Homeo X) = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun m => ModuleCat.hom_ext (hom_ext fun B x => ?_)
  exact (U.push_gen (.refl _) B subset_rfl x).trans ((U.gen_mapLabels (.refl _) _
    (fun _ => Iff.rfl) _ _ subset_rfl x).trans (congrArg _ (U.mapLabels_refl _ x)))

end FurtherProofs.BlobAction.PointRelations

end
