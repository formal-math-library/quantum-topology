/-
Two banded points on one arc split into the points of the admissible colours.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.BundleIdempotents
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Fusion
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.OtherPoints
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.WidePoint
import Canon.WRT.IntegralLattice

/-!
# The maps of a fork

Let two banded points of colours `a` and `b` lie on one arc.  The space of the surface is the direct
sum of those of the surface with one point of colour `c` instead, over the colours `c` admissible
with `a` and `b`.  The inclusions put the vertex of the three colours over the point; they and the
projections keep the lattices spanned by the connected 3-manifolds.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.fusedMap`: the morphisms of the Temperley-Lieb category at the point.

## Main statements

* `FurtherTheorems.GraphLikeBasis.IsWideEquiv.exists_forkMaps`: the direct sum.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory Function Manifold FurtherNotions.PointAction Set WRT
open Canon (PlanarMatching TLCat)
open Canon.PlanarMatching (capCup)
open Canon.TL (comp_mem_integralHoms diagram diagram_mem_integralHoms integralHoms jonesWenzl
  tensorHom)
open TuraevViro (Admissible)
open WRT.PointStateSpace (connectedLattice)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {S : ExtendedSurface} {P : BandedPoints S} {n : ℕ} {e : Fin n ↪ Fin P.count} {j : Fin n}
  {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {δ : ℂ}

variable (P e j) in
/-- The linear maps of the morphisms of the Temperley-Lieb category at the banded point `j`. -/
def fusedMap (m k : ℕ) : (TLCat.of δ m ⟶ TLCat.of δ k) →ₗ[ℂ]
    RawSpace p A (fusedPoints P e j m) →ₗ[ℂ] RawSpace p A (fusedPoints P e j k) :=
  stripMap (B := subPoints P e fun l => P.colour (e l)) j (fun l => P.colour (e l)) hp hA m k

variable (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ0 : δ ≠ 0)
include hδ hδ0

/-- The maps compose. -/
theorem fusedMap_comp {m k l : ℕ} (x : TLCat.of δ m ⟶ TLCat.of δ k)
    (y : TLCat.of δ k ⟶ TLCat.of δ l) (v : RawSpace p A (fusedPoints P e j m)) :
    fusedMap P e j hp hA m l (x ≫ y) v =
      fusedMap P e j hp hA k l y (fusedMap P e j hp hA m k x v) :=
  LinearMap.congr_fun (stripMap_comp (B := subPoints P e fun l => P.colour (e l)) j
    (fun l => P.colour (e l)) hp hA hδ hδ0 x y) v

/-- A cap with its cup makes turnbacks at the point. -/
theorem exists_fusedMap_capCup (hodd : Odd p) {m : ℕ} (r : Fin (m - 1))
    (F : PointFilling (fusedPoints P e j m)) :
    ∃ (G : PointFilling (fusedPoints P e j m)) (k k' : Fin ((fusedPoints P e j m).colour j)),
      (k : ℕ) = r ∧ (k' : ℕ) = r + 1 ∧ G.TurnsBackAt j k k' ∧
        fusedMap P e j hp hA m m (diagram δ (capCup r)) (rawMk p A F) = rawMk p A G := by
  have hm : (fusedPoints P e j m).colour j = m := update_self j m fun l => P.colour (e l)
  have hr := r.2
  let k : Fin ((fusedPoints P e j m).colour j) := ⟨r, by omega⟩
  let k' : Fin ((fusedPoints P e j m).colour j) := ⟨r + 1, by omega⟩
  obtain ⟨G, hG, hF⟩ := (stripMap_capCup (B := subPoints P e fun l => P.colour (e l)) hp hA hδ hδ0
    hodd (i := j) (c := fun l => P.colour (e l)) (k := k) (k' := k') r rfl rfl).1 F
  exact ⟨G, k, k', rfl, rfl, hG, hF⟩

/-- Turnbacks at the point are killed by the morphisms which a cap kills, and turnbacks at the other
points survive. -/
theorem fusedMap_turnsBackAt (hodd : Odd p) {m k : ℕ} {x : TLCat.of δ m ⟶ TLCat.of δ k}
    {F : PointFilling (fusedPoints P e j m)} {l : Fin n}
    {r r' : Fin ((fusedPoints P e j m).colour l)} (hr : (r : ℕ) + 1 = r')
    (hF : F.TurnsBackAt l r r')
    (hx : l = j → ∀ q : Fin (m - 1), (q : ℕ) = r → diagram δ (capCup q) ≫ x = 0) :
    fusedMap P e j hp hA m k x (rawMk p A F) ∈ Submodule.span ℂ
      {v | ∃ (G : PointFilling (fusedPoints P e j k)) (q q' : Fin ((fusedPoints P e j k).colour l)),
        l ≠ j ∧ (q : ℕ) + 1 = q' ∧ G.TurnsBackAt l q q' ∧ rawMk p A G = v} := by
  have hr' := r'.2
  by_cases hl : l = j
  · subst hl
    have hm : (fusedPoints P e l m).colour l = m := update_self l m fun l => P.colour (e l)
    rw [show fusedMap P e l hp hA m k x (rawMk p A F) = 0 from
      stripMap_eq_zero_of_turnsBackAt (B := subPoints P e fun l => P.colour (e l))
        (c := fun l => P.colour (e l)) hp hA hδ hδ0 hodd l (⟨r, by omega⟩ : Fin (m - 1))
        (hx rfl _ rfl) rfl hr.symm hF]
    exact zero_mem _
  · have hm : ∀ k, (fusedPoints P e j k).colour l = P.colour (e l) := fun k =>
      update_of_ne hl k fun l => P.colour (e l)
    have hm' := hm m
    have hk' := hm k
    refine Submodule.span_mono ?_ (stripMap_mem_span_turnsBackAt
      (B := subPoints P e fun l => P.colour (e l)) (c := fun l => P.colour (e l)) hp hA hδ hδ0 hodd
      j x hl (l := ⟨r, by show (r : ℕ) < (fusedPoints P e j k).colour l; omega⟩)
      (l' := ⟨r', by show (r' : ℕ) < (fusedPoints P e j k).colour l; omega⟩) hr rfl rfl hF)
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, _, _, hl, hr, hG, rfl⟩

variable {i₁ i₂ : Fin P.count} {γ : ℝ → S.surface.carrier} {φ : ℝ → ℝ}
  {χ : RawSpace p A (fusedPoints P e j (P.colour i₁ + P.colour i₂)) ≃ₗ[ℂ] RawSpace p A P}

/-- A linear map which is zero after caps with cups is unchanged by endomorphisms that differ from
the identity by morphisms that end in them. -/
theorem comp_fusedMap_eq {U : Type*} [AddCommGroup U] [Module ℂ U] {m : ℕ}
    {Λ : RawSpace p A (fusedPoints P e j m) →ₗ[ℂ] U} {I : Fin (m - 1) → Prop}
    (hΛ : ∀ r, I r → Λ ∘ₗ fusedMap P e j hp hA m m (diagram δ (capCup r)) = 0)
    {w : TLCat.of δ m ⟶ TLCat.of δ m} (hw : w - 𝟙 (TLCat.of δ m) ∈ Submodule.span ℂ
      {x | ∃ (y : TLCat.of δ m ⟶ TLCat.of δ m) (r : Fin (m - 1)),
        I r ∧ y ≫ diagram δ (capCup r) = x}) (v : RawSpace p A (fusedPoints P e j m)) :
    Λ (fusedMap P e j hp hA m m w v) = Λ v := by
  have h : Submodule.span ℂ {x | ∃ (y : TLCat.of δ m ⟶ TLCat.of δ m) (r : Fin (m - 1)),
      I r ∧ y ≫ diagram δ (capCup r) = x} ≤
        LinearMap.ker ((Λ.compRight ℂ).comp (fusedMap P e j hp hA m m)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, r, hr, rfl⟩
    refine LinearMap.ext fun v => ?_
    show Λ (fusedMap P e j hp hA m m (y ≫ diagram δ (capCup r)) v) = 0
    rw [fusedMap_comp hp hA hδ hδ0]
    exact LinearMap.congr_fun (hΛ r hr) _
  have h1 : Λ (fusedMap P e j hp hA m m (w - 𝟙 (TLCat.of δ m)) v) = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.1 (h hw)) v
  rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at h1
  exact h1.trans (congrArg Λ (LinearMap.congr_fun (stripMap_id
    (B := subPoints P e fun l => P.colour (e l)) j (fun l => P.colour (e l)) hp hA hδ hδ0 m) v))

/-- Integral morphisms keep the lattices spanned by connected 3-manifolds. -/
theorem map_fusedMap_mem {U : Type*} [AddCommGroup U] [Module ℂ U] {m k : ℕ}
    {N : Submodule (integralRing p A) U} {Λ : RawSpace p A (fusedPoints P e j k) →ₗ[ℂ] U}
    (hΛ : ∀ G : PointFilling (fusedPoints P e j k), ConnectedSpace G.2.1.toBordismB.carrier →
      Λ (rawMk p A G) ∈ N) {x : TLCat.of δ m ⟶ TLCat.of δ k}
    (hx : x ∈ integralHoms (integralRing p A) δ m k) {F : PointFilling (fusedPoints P e j m)}
    (hF : ConnectedSpace F.2.1.toBordismB.carrier) :
    Λ (fusedMap P e j hp hA m k x (rawMk p A F)) ∈ N := by
  refine (Submodule.span_le (p := N.comap (Λ.restrictScalars (integralRing p A)))).2 ?_
    (stripMap_mem_span_rawMk (B := subPoints P e fun l => P.colour (e l))
      (c := fun l => P.colour (e l)) hp hA hδ hδ0 j hx F)
  rintro _ ⟨L, hL, rfl⟩
  exact hΛ _ hF

omit hδ0 in
/-- **The maps of a fork.** -/
theorem IsWideEquiv.exists_forkMaps (hχ : IsWideEquiv i₁ i₂ γ φ χ) (hpp : p.Prime) (hodd : Odd p)
    (ha : P.colour i₁ + 2 ≤ p) (hb : P.colour i₂ + 2 ≤ p)
    {V : ∀ c, TLCat.of δ c ⟶ TLCat.of δ (P.colour i₁ + P.colour i₂)}
    (hV : ∀ c, Admissible p (P.colour i₁) (P.colour i₂) c →
      IsVertexDiagram (P.colour i₁) (P.colour i₂) (V c)) :
    ∃ (t : ∀ c, PointStateSpace p A (fusedPoints P e j c) →ₗ[ℂ] PointStateSpace p A P)
      (r : ∀ c, PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A (fusedPoints P e j c)),
      (∀ c, Admissible p (P.colour i₁) (P.colour i₂) c →
        (∀ x, t c (toState p A _ x) = toState p A P (χ (fusedMap P e j hp hA c _ (V c)
          (fusedMap P e j hp hA c c (jonesWenzl δ c).asHom x)))) ∧
        (∀ x ∈ connectedLattice p A (fusedPoints P e j c), t c x ∈ connectedLattice p A P) ∧
        (∀ x ∈ connectedLattice p A P, r c x ∈ connectedLattice p A (fusedPoints P e j c)) ∧
        (∀ x, r c (t c x) = x) ∧ ∀ x,
          r c (toState p A P (χ (fusedMap P e j hp hA c _ (V c) x))) = toState p A _ x) ∧
      (∀ c c', Admissible p (P.colour i₁) (P.colour i₂) c →
        Admissible p (P.colour i₁) (P.colour i₂) c' → c ≠ c' → ∀ x, r c (t c' x) = 0) ∧
      ∀ x, ∑ c ∈ Finset.range p with Admissible p (P.colour i₁) (P.colour i₂) c,
        t c (r c x) = x := by
  have hδ0 : δ ≠ 0 := by
    simpa using (isUnit_chebyshevS hpp hodd hA hδ (j := 1) (by omega)).ne_zero
  have hδR : δ ∈ integralRing p A := by
    obtain ⟨d, rfl, -⟩ := exists_loopValue hpp hodd hA hδ
    exact d.2
  obtain ⟨M, hM, hMV, hneg⟩ := exists_fusion hpp hodd hA hδ ha hb hV
  set w := tensorHom δ (jonesWenzl δ (P.colour i₁)).asHom (jonesWenzl δ (P.colour i₂)).asHom with hw
  let Λ := toState p A P ∘ₗ χ.toLinearMap
  have hc2 : ∀ {c}, Admissible p (P.colour i₁) (P.colour i₂) c → c + 2 ≤ p := fun h => h.2.2.1
  -- caps with cups
  have hK₁ : ∀ r : Fin (P.colour i₁ + P.colour i₂ - 1), (r : ℕ) + 1 ≠ P.colour i₁ →
      Λ ∘ₗ fusedMap P e j hp hA _ _ (diagram δ (capCup r)) = 0 := fun r hr => by
    refine raw_hom_ext fun F => ?_
    obtain ⟨G, k, k', hk, hk', hG, hF⟩ := exists_fusedMap_capCup hp hA hδ hδ0 hodd r F
    rw [LinearMap.comp_apply, hF]
    exact hχ.toState_eq_zero G j k k' (by omega) (fun _ => by omega) hG
  have hK₂ : ∀ (c : ℕ) (r : Fin (c - 1)), True →
      toState p A (fusedPoints P e j c) ∘ₗ fusedMap P e j hp hA c c (diagram δ (capCup r)) = 0 :=
    fun c r _ => by
      refine raw_hom_ext fun F => ?_
      obtain ⟨G, k, k', hk, hk', ⟨d, hd, hG⟩, hF⟩ := exists_fusedMap_capCup hp hA hδ hδ0 hodd r F
      rw [LinearMap.comp_apply, hF]
      exact PointStateSpace.mk_eq_zero_of_hasTurnback ⟨j, k, k', d, by omega, hd, hG⟩
  have hE₁ : ∀ v, Λ (fusedMap P e j hp hA _ _ w v) = Λ v :=
    comp_fusedMap_eq hp hA hδ hδ0 hK₁ (tensorHom_sub_id_mem hpp hodd hA hδ ha hb)
  have hE₂ : ∀ {c}, Admissible p (P.colour i₁) (P.colour i₂) c → ∀ v,
      toState p A _ (fusedMap P e j hp hA c c (jonesWenzl δ c).asHom v) = toState p A _ v :=
    fun {c} hc => comp_fusedMap_eq hp hA hδ hδ0 (hK₂ c) (by
      simpa using jonesWenzl_sub_id_mem hpp hodd hA hδ (hc2 hc))
  -- the maps
  have ht : ∀ c, ∃ t : PointStateSpace p A (fusedPoints P e j c) →ₗ[ℂ] PointStateSpace p A P,
      Admissible p (P.colour i₁) (P.colour i₂) c → ∀ x, t (toState p A _ x) =
        Λ (fusedMap P e j hp hA c _ ((jonesWenzl δ c).asHom ≫ V c) x) := fun c => by
    by_cases hc : Admissible p (P.colour i₁) (P.colour i₂) c
    · obtain ⟨t, ht⟩ := exists_stateMap (Λ ∘ₗ fusedMap P e j hp hA c _
        ((jonesWenzl δ c).asHom ≫ V c)) fun F hF => by
          obtain ⟨l, k, k', d, hk, hd, hF⟩ := hF
          refine (Submodule.span_le (p := LinearMap.ker Λ)).2 ?_
            (fusedMap_turnsBackAt hp hA hδ hδ0 hodd hk ⟨d, hd, hF⟩ fun _ q _ => by
              rw [← Category.assoc, capCup_comp_jonesWenzl hpp hodd hA hδ (hc2 hc),
                Limits.zero_comp])
          rintro _ ⟨G, q, q', hl, hq, hG, rfl⟩
          exact hχ.toState_eq_zero G l q q' hq (fun h => (hl h).elim) hG
      exact ⟨t, fun _ x => LinearMap.congr_fun ht x⟩
    · exact ⟨0, fun h => (hc h).elim⟩
  have hr : ∀ c, ∃ r : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A (fusedPoints P e j c),
      Admissible p (P.colour i₁) (P.colour i₂) c → ∀ x, r (Λ x) =
        toState p A _ (fusedMap P e j hp hA _ c (M c) x) := fun c => by
    by_cases hc : Admissible p (P.colour i₁) (P.colour i₂) c
    · obtain ⟨r, hr⟩ := exists_stateMap (toState p A _ ∘ₗ fusedMap P e j hp hA _ c (M c) ∘ₗ
        χ.symm.toLinearMap) fun F hF => by
          obtain ⟨G, l, k, k', hk, hl, hG, hF⟩ := hχ.exists_turnback F hF
          rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hF, LinearEquiv.coe_coe,
            LinearEquiv.symm_apply_apply]
          refine (Submodule.span_le (p := LinearMap.ker (toState p A _))).2 ?_
            (fusedMap_turnsBackAt hp hA hδ hδ0 hodd hk hG fun e' q hq => by
              rw [← (hM c hc).2.1, ← Category.assoc, capCup_comp_tensorHom hpp hodd hA hδ ha hb q
                (by have := hl e'; omega), Limits.zero_comp])
          rintro _ ⟨G, q, q', hl, hq, ⟨d, hd, hG⟩, rfl⟩
          exact PointStateSpace.mk_eq_zero_of_hasTurnback ⟨l, q, q', d, hq, hd, hG⟩
      exact ⟨r, fun _ x => (LinearMap.congr_fun hr _).trans
        (congrArg (fun y => toState p A _ (fusedMap P e j hp hA _ c (M c) y))
          (χ.symm_apply_apply x))⟩
    · exact ⟨0, fun h => (hc h).elim⟩
  choose t ht using ht
  choose r hr using hr
  have hrt : ∀ {c c'}, Admissible p (P.colour i₁) (P.colour i₂) c →
      Admissible p (P.colour i₁) (P.colour i₂) c' → ∀ x, r c' (t c (toState p A _ x)) =
        toState p A _ (fusedMap P e j hp hA c c' (vertexHom _ _ (V c) ≫ M c') x) :=
    fun {c c'} hc hc' x => by
      rw [ht c hc, hr c' hc', ← fusedMap_comp hp hA hδ hδ0, vertexHom, Category.assoc,
        Category.assoc, Category.assoc, (hM c' hc').2.1]
  have hsurj : ∀ x, ∃ y, Λ y = x := fun x => by
    obtain ⟨y, rfl⟩ := surjective_toState x
    exact ⟨χ.symm y, congrArg _ (χ.apply_symm_apply y)⟩
  refine ⟨t, r, fun c hc => ⟨fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x => ?_, fun x => ?_⟩,
    fun c c' hc hc' hne x => ?_, fun x => ?_⟩
  · rw [ht c hc, fusedMap_comp hp hA hδ hδ0]
    rfl
  · refine (Submodule.span_le (p := (connectedLattice p A P).comap
      ((t c).restrictScalars (integralRing p A)))).2 ?_ hx
    rintro _ ⟨F, hF, rfl⟩
    show t c (toState p A _ (rawMk p A F)) ∈ connectedLattice p A P
    obtain ⟨D, hD, -⟩ := hV c hc
    rw [ht c hc, hD]
    refine map_fusedMap_mem hp hA hδ hδ0 (fun G hG => ?_) (comp_mem_integralHoms hδR
      (jonesWenzl_mem_integralHoms hpp hodd hA hδ (hc2 hc)) (diagram_mem_integralHoms _)) hF
    obtain ⟨θ, Φ, -, -, -, -, -, -, -, hT, hΛ⟩ := hχ.exists_slide G one_pos
    exact Submodule.subset_span ⟨_, hG, hΛ.symm⟩
  · refine (Submodule.span_le (p := (connectedLattice p A _).comap
      ((r c).restrictScalars (integralRing p A)))).2 ?_ hx
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨G, hG, hGF⟩ := hχ.exists_rawMk F
    show r c (toState p A _ (rawMk p A F)) ∈ connectedLattice p A _
    rw [← hGF]
    show r c (Λ (rawMk p A G)) ∈ connectedLattice p A _
    rw [hr c hc]
    exact map_fusedMap_mem hp hA hδ hδ0 (N := connectedLattice p A _)
      (fun G hG => Submodule.subset_span ⟨G, hG, rfl⟩) (hM c hc).1 (hG hF)
  · obtain ⟨y, rfl⟩ := surjective_toState x
    rw [hrt hc hc, (hM c hc).2.2.2, hE₂ hc]
  · -- the vertex and its left inverse make the idempotent
    obtain ⟨a, h₁, h₂⟩ := exists_comp_jonesWenzl_eq hpp hodd hA hδ (hc2 hc) (V c ≫ M c)
    have h₃ := (hM c hc).2.2.2
    rw [Category.assoc, (hM c hc).2.2.1] at h₁
    rw [vertexHom, Category.assoc, Category.assoc, (hM c hc).2.1, h₂, ← h₁] at h₃
    refine (hr c hc _).trans ?_
    rw [← fusedMap_comp hp hA hδ hδ0, h₃, hE₂ hc]
  · obtain ⟨y, rfl⟩ := surjective_toState x
    rw [hrt hc' hc, hMV c' c hc' hc hne.symm, map_zero, LinearMap.zero_apply, map_zero]
  · obtain ⟨y, rfl⟩ := hsurj x
    have h : ∀ c ∈ {c ∈ Finset.range p | Admissible p (P.colour i₁) (P.colour i₂) c},
        t c (r c (Λ y)) = Λ (fusedMap P e j hp hA _ _ (M c ≫ vertexHom _ _ (V c)) y) :=
      fun c hc => by
        have hc := (Finset.mem_filter.1 hc).2
        rw [hr c hc, ht c hc, ← fusedMap_comp hp hA hδ hδ0, ← hE₁, ← fusedMap_comp hp hA hδ hδ0,
          vertexHom, Category.assoc, Category.assoc]
    have h0 : fusedMap P e j hp hA _ _ (w - ∑ c ∈ Finset.range p with
        Admissible p (P.colour i₁) (P.colour i₂) c, M c ≫ vertexHom _ _ (V c)) y = 0 :=
      LinearMap.congr_fun (stripMap_eq_zero (B := subPoints P e fun l => P.colour (e l)) j
        (fun l => P.colour (e l)) hp hA hδ hδ0 hodd hneg) y
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
    rw [Finset.sum_congr rfl h, ← map_sum, ← LinearMap.sum_apply, ← map_sum]
    exact (congrArg Λ h0.symm).trans (hE₁ y)

end FurtherTheorems.GraphLikeBasis
