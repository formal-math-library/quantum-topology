/-
Regions of a manifold, moved by families of homeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.HomeoFamilies
import Canon.Lemmas.FurtherProofs.BlobAction.ModelTotal
import Canon.Lemmas.FurtherProofs.BlobAction.MovedColimit

/-!
# Regions moved by the simplicial group of homeomorphisms

Let a functor on a preorder of regions of a compact manifold `X` have an action of the vertices of
the simplicial group of homeomorphisms of `X`.  A region that is moved by a family of homeomorphisms
is also moved by a family that starts at the identity, so that the results on such families apply to
the strict model of the functor.

## Main definitions

* `FurtherProofs.BlobAction.homeoAction`: the action, with the families that are the identity
  outside the regions.

## Main results

* `FurtherProofs.BlobAction.homotopy_strictModel`: the families of homeomorphisms do not matter in
  the strict model.
-/

open CategoryTheory Opposite Simplicial PLBlob PLBlob.homeoGroup PLFamily Set Topology

noncomputable section

universe v w

namespace FurtherProofs.BlobAction

theorem map_const_apply {G : SimplicialObject GrpCat.{v}} {q : ℕ} (f : G.obj (op ⦋q⦌)) :
    G.map (SimplexCategory.const ⦋q⦌ ⦋q⦌ 0).op f =
      constant (op ⦋q⦌) (vertex (n := op ⦋q⦌) 0 f) :=
  (map_map_apply (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op f).symm

variable {m : ℕ} {X : Manifold (m + 1)} {n : SimplexCategoryᵒᵖ}

theorem vertex_apply (j : Fin (n.unop.len + 1)) (f : (homeoGroup X).obj n)
    (t : stdSimplex ℝ (Fin 1)) (x : X) :
    member (vertex j f) t x = member f (stdSimplex.vertex j) x := by
  obtain rfl : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
  change member f (stdSimplex.map _ (stdSimplex.vertex 0)) x = _
  rw [stdSimplex.map_vertex]
  rfl

theorem constant_apply (g : (homeoGroup X) _⦋0⦌) (t : stdSimplex ℝ (Fin (n.unop.len + 1))) (x : X) :
    member (constant n g) t x = member g default x :=
  congrArg (fun t : stdSimplex ℝ (Fin 1) => member g t x) (Subsingleton.elim _ _)

/-- The families of homeomorphisms that are the identity outside a set. -/
def supportedIn (n : SimplexCategoryᵒᵖ) (s : Set X) : Subgroup ((homeoGroup X).obj n) where
  carrier := {f | ∀ t, ∀ x ∉ s, member f t x = x}
  mul_mem' {f _} hf hg t x hx := (congrArg (member f t) (hg t x hx)).trans (hf t x hx)
  one_mem' _ _ _ := rfl
  inv_mem' {f} hf t x hx := (member f t).symm_apply_eq.2 (hf t x hx).symm

theorem mem_supportedIn {s : Set X} {f : (homeoGroup X).obj n} :
    f ∈ supportedIn n s ↔ ∀ t, ∀ x ∉ s, member f t x = x :=
  Iff.rfl

theorem supportedIn_univ : supportedIn (X := X) n univ = ⊤ :=
  eq_top_iff.2 fun _ _ _ x hx => (hx (mem_univ x)).elim

variable {K : Type} [Preorder K] {move : (homeoGroup X) _⦋0⦌ →* (K ≃o K)} {k : Type w} [CommRing k]
  {L : Coefficients.{w, 0, w} k K} (O : K →o Set X)
  (hO : ∀ g a, O (move g a) = member g default '' O a)

/-- An action of the vertices on a functor on regions, with the families that are the identity
outside the regions. -/
def homeoAction (A : L.Action move)
    (h₁ : ∀ {b : K} {e : (homeoGroup X) _⦋1⦌}, e ∈ supportedIn (op ⦋1⦌) (O b) →
      vertex (n := op ⦋1⦌) 0 e = 1 → move (vertex (n := op ⦋1⦌) 1 e) b ≤ b)
    (h₂ : ∀ (i : ℕ) {b : K} {e : (homeoGroup X) _⦋1⦌}, e ∈ supportedIn (op ⦋1⦌) (O b) →
      vertex (n := op ⦋1⦌) 0 e = 1 → ∀ (h : move (vertex (n := op ⦋1⦌) 1 e) b ≤ b) (x : L.X i b),
        A.push i h x = x) : RegionAction move L where
  toAction := A
  supp n b := supportedIn n (O b)
  map_mem_supp θ b g hg t x hx := hg _ x hx
  conj_mem_supp {n h a b g} hab hg t x hx := by
    have hx' : (member h default).symm x ∉ O a := fun h' => hx <| O.monotone hab <| by
      rw [hO]
      exact ⟨_, h', (member h default).apply_symm_apply x⟩
    have e := (constant_apply h t _).trans ((member h default).apply_symm_apply x)
    change member (constant n h) t (member g t ((member (constant n h) t).symm x)) = x
    rw [(member (constant n h) t).symm_apply_eq.2 e.symm, hg t _ hx', e]
  move_le_of_mem_supp := h₁
  push_of_mem_supp := h₂

section Comparison

/-- The family that starts at the identity and differs from a given one by a constant family. -/
def normal (f : (homeoGroup X).obj n) : (homeoGroup X).obj n := f * (constant n (vertex 0 f))⁻¹

theorem normal_apply (f : (homeoGroup X).obj n) (t : stdSimplex ℝ (Fin (n.unop.len + 1))) (x : X) :
    member (normal f) t (member f (stdSimplex.vertex 0) x) = member f t x := by
  have e := (constant_apply (n := n) (vertex 0 f) t x).trans (vertex_apply 0 f default x)
  exact congrArg (member f t) ((member (constant n (vertex 0 f)) t).symm_apply_eq.2 e.symm)

theorem vertex_eq_one {f : (homeoGroup X).obj n} (hf : ∀ x, member f (stdSimplex.vertex 0) x = x) :
    vertex 0 f = 1 :=
  homeoGroup.ext fun t x => (vertex_apply 0 f t x).trans (hf x)

variable (n) in
/-- The regions moved by families that start at the identity. -/
abbrev Moved : Type :=
  MovedRegion O (Subtype.val : X → Fin X.ambientDim → ℝ) (0 : Fin (n.unop.len + 1)) (range X.incl)

variable {O} (R : RegionAction move L) (hR : ∀ n b, R.supp n b = supportedIn n (O b))

include hO hR in
/-- The normal families of comparable moved regions agree outside the larger region. -/
theorem normal_eqOn {p q : R.carriers.Place n} (h : p ≤ q) (t) {x : X} (hx : x ∉ O (R.place n q)) :
    member (normal p.simplex) t x = member (normal q.simplex) t x := by
  obtain ⟨y, rfl⟩ := (member q.simplex (stdSimplex.vertex 0)).surjective x
  obtain ⟨z, hz⟩ := (member p.simplex (stdSimplex.vertex 0)).surjective
    (member q.simplex (stdSimplex.vertex 0) y)
  have hy : y ∉ O q.region := fun hy => hx <| by
    change _ ∈ O (move (vertex 0 q.simplex) q.region)
    rw [hO]
    exact ⟨y, hy, vertex_apply 0 q.simplex default y⟩
  have h₁ : normal (q.simplex⁻¹ * p.simplex) ∈ supportedIn n (O q.region) := hR n _ ▸ h.2
  have h₂ : member (q.simplex⁻¹ * p.simplex) (stdSimplex.vertex 0) z = y := by
    rw [member_mul, member_inv, hz, Homeomorph.symm_apply_apply]
  have h₃ : member p.simplex t z = member q.simplex t y := by
    have h := normal_apply (q.simplex⁻¹ * p.simplex) t z
    rw [h₂, h₁ t y hy, member_mul, member_inv] at h
    exact (member q.simplex t).symm_apply_eq.1 h.symm
  rw [normal_apply, ← h₃, ← normal_apply p.simplex t z, hz]

/-- A moved region as a region that is moved by a family that starts at the identity. -/
def normalize (n : SimplexCategoryᵒᵖ) : R.carriers.Place n →o Moved n O where
  toFun p :=
    { region := R.place n p
      family := toFamily (normal p.simplex)
      apply_vertex x := by
        obtain ⟨y, rfl⟩ := (member p.simplex (stdSimplex.vertex 0)).surjective x
        rw [toFamily_apply, normal_apply]
      apply_of_mem x hx t := by
        rw [toFamily_apply, member_of_mem_range _ t hx] }
  monotone' p q h := ⟨(R.place n).monotone h, fun t x hx => by
    rw [toFamily_apply, toFamily_apply, normal_eqOn hO R hR h t hx]⟩

/-- The family of a moved region. -/
def Moved.simplex (b : Moved n O) : (homeoGroup X).obj n := ofFamily b.family b.apply_of_mem

theorem Moved.simplex_vertex (b : Moved n O) (x : X) :
    member b.simplex (stdSimplex.vertex 0) x = x :=
  congrArg Prod.snd (b.apply_vertex x)

theorem Moved.vertex_inv_mul (b c : Moved n O) : vertex 0 (c.simplex⁻¹ * b.simplex) = 1 := by
  rw [map_mul, map_inv, vertex_eq_one b.simplex_vertex, vertex_eq_one c.simplex_vertex, inv_one,
    one_mul]

/-- A region moved by a family that starts at the identity as a moved region. -/
def toPlace (n : SimplexCategoryᵒᵖ) : Moved n O →o R.carriers.Place n where
  toFun b := ⟨Moved.simplex b, b.region⟩
  monotone' b c h := by
    refine ⟨?_, ?_⟩
    · rw [Moved.vertex_inv_mul]
      exact Coefficients.Action.move_one_le.2 h.1
    · rw [Moved.vertex_inv_mul, map_one, inv_one, mul_one, hR]
      intro t x hx
      exact (member (Moved.simplex c) t).symm_apply_eq.2 (congrArg Prod.snd (h.2 t x hx))

/-- The comparison of the functors on moved regions. -/
def normalizeHom (n : SimplexCategoryᵒᵖ) : CoefficientsHom (R.carriers.coefficients n)
    (L.comp (MovedRegion.regionHom O _ _ _)) (normalize hO R hR n) where
  app := (R.placeHom n).app
  res_app := (R.placeHom n).res_app
  d_app := (R.placeHom n).d_app

/-- The comparison of the functors on moved regions. -/
def toPlaceHom (n : SimplexCategoryᵒᵖ) : CoefficientsHom
    (L.comp (MovedRegion.regionHom O _ _ _)) (R.carriers.coefficients n) (toPlace R hR n) where
  app i b := (LinearMap.id : L.X i b.region →ₗ[k] L.X i b.region)
  res_app i b c h x := (R.push_congr i (Moved.vertex_inv_mul b c) _
    (Coefficients.Action.move_one_le.2 h.1) x).trans (R.push_one i _ h.1 x)
  d_app _ _ _ := rfl

theorem simplex_normalize (p : R.carriers.Place n) :
    (normalize hO R hR n p).simplex⁻¹ * p.simplex = constant n (vertex 0 p.simplex) := by
  have h : (normalize hO R hR n p).simplex = normal p.simplex := ofFamily_toFamily _ _
  rw [h, normal, mul_inv_rev, inv_inv, inv_mul_cancel_right]

theorem le_toPlace_normalize (p : R.carriers.Place n) :
    p ≤ toPlace R hR n (normalize hO R hR n p) := by
  have h := simplex_normalize hO R hR p
  refine (congrArg (R.carriers.Carries · p.region (move (vertex 0 p.simplex) p.region)) h).mpr
    ⟨?_, ?_⟩
  · rw [vertex_constant]
  · rw [vertex_constant, mul_inv_cancel]
    exact one_mem _

variable (O n) in
/-- A region at rest. -/
abbrev atRest (t : K) : Moved n O := MovedRegion.rest O _ _ _ t

theorem normalize_top_le (t : K) :
    normalize hO R hR n (R.carriers.top t n) ≤ atRest n O t := by
  have h₁ : vertex (n := n) 0 (1 : (homeoGroup X).obj n) = 1 := map_one _
  refine ⟨?_, fun s x _ => Prod.ext rfl ?_⟩
  · change move (vertex 0 (1 : (homeoGroup X).obj n)) t ≤ t
    rw [h₁]
    exact Coefficients.Action.move_one_le.2 le_rfl
  · change member (normal (1 : (homeoGroup X).obj n)) s x = x
    rw [normal, h₁, map_one, inv_one, mul_one]
    rfl

/-- An endomorphism of a retract that comes from an endomorphism homotopic to the identity. -/
theorem homotopy_id_of_retract {A B : ChainComplex (ModuleCat.{w} k) ℕ} {α : A ⟶ B} {β : B ⟶ A}
    {ρ : A ⟶ A} {τ : B ⟶ B} (h₁ : Nonempty (Homotopy (𝟙 A) (α ≫ β))) (e : β ≫ ρ = τ ≫ β)
    (h₂ : Nonempty (Homotopy (𝟙 B) τ)) : Nonempty (Homotopy ρ (𝟙 A)) := by
  let Q := HomotopyCategory.quotient (ModuleCat k) (ComplexShape.down ℕ)
  have h₁ := HomotopyCategory.eq_of_homotopy _ _ h₁.some
  have h₂ := HomotopyCategory.eq_of_homotopy _ _ h₂.some
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
  have e : Q.map β ≫ Q.map ρ = Q.map β := by
    rw [← Q.map_comp, e, Q.map_comp, ← h₂, Q.map_id, Category.id_comp]
  rw [Q.map_comp] at h₁
  calc Q.map ρ = Q.map (𝟙 A) ≫ Q.map ρ := by rw [Q.map_id, Category.id_comp]
    _ = Q.map (𝟙 A) := by rw [h₁, Category.assoc, e]

variable {U : Set K} {t : K} (ht : ∀ a, a ≤ t) (hs : ∀ n, R.supp n t = ⊤)

include hO hR in
/-- The map of the strict model that makes all families constant comes from the one that brings the
moved regions to rest. -/
theorem homotopy_const (hU : ∀ g, ∀ a ∈ U, move g a ∈ U) (q : ℕ)
    (h : Nonempty (Homotopy (𝟙 ((L.comp (MovedRegion.regionHom O _ _ _)).hocolim
      (MovedRegion.regionHom O _ _ _ ⁻¹' U) (atRest (op ⦋q⦌) O t)))
      ((likeHom L (atRest (op ⦋q⦌) O t)).hocolim (movedLike_mem _) (movedLike_self_le _)))) :
    Nonempty (Homotopy ((R.strictModel U ht hs).map (SimplexCategory.const ⦋q⦌ ⦋q⦌ 0).op)
      (𝟙 _)) := by
  let θ := (SimplexCategory.const ⦋q⦌ ⦋q⦌ 0).op
  have hVβ : toPlace R hR (op ⦋q⦌) (atRest (op ⦋q⦌) O t) ≤ R.carriers.top t _ :=
    R.carriers.le_top (R.carries_top ht hs) _
  have h₁ := (normalizeHom hO R hR (op ⦋q⦌)).homotopy_id_comp (toPlaceHom R hR _)
    (S := R.carriers.places U _) (S₁ := MovedRegion.regionHom O _ _ _ ⁻¹' U)
    (R.place_mem hU _) (fun _ h => h) (le_toPlace_normalize hO R hR)
    (fun i p x => R.push_congr i ((congrArg (vertex 0) (simplex_normalize hO R hR p)).trans
      (vertex_constant 0 _)) _ _ x) (normalize_top_le hO R hR t) hVβ
  have hc (b : Moved (op ⦋q⦌) O) : (homeoGroup X).map θ b.simplex =
      Moved.simplex (movedLike (atRest (op ⦋q⦌) O t) b.region) :=
    (map_const_apply b.simplex).trans
      ((congrArg (constant _) (vertex_eq_one b.simplex_vertex)).trans (map_one _))
  have hp (b : Moved (op ⦋q⦌) O) : R.carriers.mapPlace θ (toPlace R hR _ b) =
      toPlace R hR _ (movedLike (atRest (op ⦋q⦌) O t) b.region) :=
    Carriers.Place.ext (hc b) rfl
  have e := (toPlaceHom R hR (op ⦋q⦌)).hocolim_comp_congr (R.carriers.mapHom θ)
    (likeHom L (atRest (op ⦋q⦌) O t)) (toPlaceHom R hR (op ⦋q⦌))
    (S := MovedRegion.regionHom O _ _ _ ⁻¹' U) (S₁ := R.carriers.places U _)
    (S' := R.carriers.places U _) (fun _ h => h)
    (R.carriers.mapPlace_mem U θ) (movedLike_mem _) (fun _ h => h)
    hp (fun i b x => by
      exact (R.carriers.push_inv_mul i (hc b) (hp b).le x).trans (L.res_self i le_rfl x).symm) hVβ
    (R.carriers.le_top (R.carries_top ht hs) _) (movedLike_self_le _) hVβ
  exact homotopy_id_of_retract h₁ e h

include hO hR in
/-- **Families of homeomorphisms do not matter** in the strict model, if the functor vanishes at the
whole space, is the homotopy colimit of its values at small regions, and if small regions can be
enlarged near each point. -/
theorem homotopy_strictModel (hU : ∀ g, ∀ a ∈ U, move g a ∈ U) {𝒮 : Set (Set K)} (h𝒮 : 𝒮.Nonempty)
    (hH : ∀ v, ∀ S ∈ 𝒮, ∃ S' ∈ 𝒮, S' ⊆ S ∧ Enlarges O (range X.incl) v S' S)
    (h𝒮U : ∀ S ∈ 𝒮, S ⊆ U) (hL : ∀ S ∈ 𝒮, ∀ v ∈ U, ContractsBelow (L.resolution S) v ⊤)
    (h0 : ∀ i, Subsingleton (L.X i t)) (q : ℕ) : Nonempty (Homotopy
      ((R.strictModel U ht hs).map (SimplexCategory.const ⦋q⦌ ⦋q⦌ 0).op) (𝟙 _)) :=
  have : ∀ i, Subsingleton (L.X i (atRest (op ⦋q⦌) O t).region) := h0
  homotopy_const hO R hR ht hs hU q (homotopy_movedLike L .subtypeVal h𝒮 hH h𝒮U hL _)

end Comparison

end FurtherProofs.BlobAction

end
