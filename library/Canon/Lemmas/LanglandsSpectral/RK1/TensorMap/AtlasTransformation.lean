import Canon.Lemmas.LanglandsSpectral.RK1.PathPoints.UnitCocycle
import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.PicardLoop
import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.PointwiseCocycle

/-!
# Natural isomorphisms from pointwise ones on a prestack with an atlas of schemes

Let a prestack have automorphisms that are monodromies of loops and a family of maps from one
reduced separated quasi-compact scheme between whose values morphisms keep the index and the
point.  Two morphisms to the classifying stack of `𝔾ₘ` with isomorphic values at the reduced
points, the second with trivial values on the family, are then isomorphic naturally on the
reduced points reached from the family: the failure of naturality is one on automorphisms, so it
comes from a cocycle of units on the scheme, which is a coboundary.

Original citation: Mumford, Picard groups of moduli problems.
See more: Gaitsgory and Rozenblyum, Crystals and D-modules, arXiv:1111.2087, 6.1 (after Mumford,
1965).

## Main results

* `LanglandsSpectral.RK1.comparisonUnit_vertical`.
* `LanglandsSpectral.RK1.exists_natural_of_atlas`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory DerivedGeometry ClassicalLanglands
open UnitCocycle (push push_push)

noncomputable section

namespace LanglandsSpectral.RK1

section Units

variable {k : Type u} [CommRing k]

/-- Units moved along identifications of algebras commute with conjugate maps. -/
theorem unitMap_eqToHom_comm {A A' B B' : CommAlgCat.{u} k} (hA : A' = A) (hB : B' = B)
    {f : A' ⟶ B'} {h : A ⟶ B} (hf : f = eqToHom hA ≫ h ≫ eqToHom hB.symm) (c : A'ˣ) :
    unitMap (eqToHom hB) (unitMap f c) = unitMap h (unitMap (eqToHom hA) c) := by
  subst hA hB
  obtain rfl : f = h := by simpa using hf
  exact Units.ext rfl

/-- A unit moved to an equal algebra and back. -/
theorem unitMap_eqToHom_symm {A A' : CommAlgCat.{u} k} (h : A' = A) (c : A'ˣ) :
    unitMap (eqToHom h.symm) (unitMap (eqToHom h) c) = c := by
  subst h
  exact Units.ext rfl

/-- Identifications on both sides cancel. -/
theorem eqToHom_conj_cancel {C : Type*} [Category* C] {a b c c' : C} (h : a = b) (f : a ⟶ c)
    (hc : c = c') : (eqToHom h ≫ (eqToHom h.symm ≫ f) ≫ eqToHom hc) ≫ eqToHom hc.symm = f := by
  subst h hc
  simp

/-- The units of polynomials over a reduced algebra are those of the algebra. -/
theorem exists_unitMap_constHom {R R' S : CommAlgCat.{u} k} [_root_.IsReduced R] (hR : R' = R)
    (hS : S = polyObj R) {f : R' ⟶ S} (hf : f = eqToHom hR ≫ constHom R ≫ eqToHom hS.symm)
    (U : Sˣ) : ∃ a, unitMap f a = U := by
  subst hR hS
  obtain rfl : f = constHom R' := by simpa using hf
  obtain ⟨a, ha⟩ := UnitCocycle.exists_C_eq_of_isUnit U.isUnit
  exact ⟨a, Units.ext ha⟩

end Units

variable {K : CommRingCat.{u}} {N : ClassicalPrestack K}
  {F F' : N.toBasedCategory ⥤ᵇ (classifyingGm K).toBasedCategory}
  (φ : ∀ q, _root_.IsReduced (N.p.obj q) → (F.obj q ⟶ F'.obj q))
  (hφ : ∀ q hq, (classifyingGm K).p.map (φ q hq) =
    eqToHom ((F.w_obj q).trans (F'.w_obj q).symm))
  (hloop : ∀ {q : N.obj} (a : q ⟶ q), N.p.map a = 𝟙 _ →
    ∃ (q₁ q' : N.obj) (_ : N.p.obj q₁ = polyObj (N.p.obj q))
      (_ : N.p.obj q' = loopObj (N.p.obj q)) (i : q ⟶ q₁) (e₀ e₁ : q₁ ⟶ q) (χ : q' ⟶ q₁),
      (∃ h : N.p.obj q₁ = polyObj (N.p.obj q), N.p.map i = constHom _ ≫ eqToHom h.symm) ∧
      i ≫ e₀ = 𝟙 q ∧ i ≫ e₁ = 𝟙 q ∧ χ ≫ e₁ = (χ ≫ e₀) ≫ a)

include hloop

/-- **The comparison unit of an automorphism over the identity is one.** -/
theorem comparisonUnit_vertical {q : N.obj} (hq : _root_.IsReduced (N.p.obj q))
    (htq : IsTrivialised (F'.obj q)) (a : q ⟶ q) (ha : N.p.map a = 𝟙 _) :
    comparisonUnit φ hφ hq hq htq a = 1 := by
  obtain ⟨q₁, q', h₁, h', i, e₀, e₁, χ, ⟨_, hi⟩, hi₀, hi₁, hmon⟩ := hloop a ha
  have := hq
  have hq₁ : _root_.IsReduced (N.p.obj q₁) := by
    rw [h₁]
    exact isReduced_polynomial _
  have hq' : _root_.IsReduced (N.p.obj q') := by
    rw [h']
    have : _root_.IsReduced (polyObj (N.p.obj q)) := isReduced_polynomial _
    exact isReduced_of_injective (loopHom (N.p.obj q)).hom Subtype.val_injective
  refine comparisonUnit_eq_one_of_loop φ hφ hq hq₁ hq' htq ha hi₀ hi₁ (fun U => ?_) hmon
  refine exists_unitMap_constHom (F'.w_obj q) ((F'.w_obj q₁).trans h₁) ?_ U
  rw [baseOf_map, hi]
  simp

omit hloop

/-- Morphisms with one map of algebras push units alike. -/
theorem push_map_congr {p q : N.obj} {f g : p ⟶ q} (h : N.p.map f = N.p.map g)
    (c : ((classifyingGm K).p.obj (F'.obj p))ˣ) :
    push (classifyingGm K).p (F'.map f) c = push (classifyingGm K).p (F'.map g) c := by
  change unitMap ((classifyingGm K).p.map (F'.map f)) c =
    unitMap ((classifyingGm K).p.map (F'.map g)) c
  rw [baseOf_map, baseOf_map, h]

omit hloop in
/-- Where a morphism between sources of two others has a coboundary as comparison unit, so does
the morphism between their targets. -/
theorem comparisonUnit_eq_of_square {a a' p q : N.obj} (ha : _root_.IsReduced (N.p.obj a))
    (ha' : _root_.IsReduced (N.p.obj a')) (hp : _root_.IsReduced (N.p.obj p))
    (hq : _root_.IsReduced (N.p.obj q)) (hta' : IsTrivialised (F'.obj a'))
    (htp : IsTrivialised (F'.obj p)) (htq : IsTrivialised (F'.obj q)) {g : a ⟶ p} {g' : a' ⟶ q}
    {f : p ⟶ q} {m : a ⟶ a'} (h : m ≫ g' = g ≫ f) {v : ((classifyingGm K).p.obj (F'.obj a))ˣ}
    {v' : ((classifyingGm K).p.obj (F'.obj a'))ˣ}
    (hm : comparisonUnit φ hφ ha ha' hta' m = (push (classifyingGm K).p (F'.map m) v)⁻¹ * v') :
    comparisonUnit φ hφ hp hq htq f =
      (push (classifyingGm K).p (F'.map f)
          (push (classifyingGm K).p (F'.map g) v * comparisonUnit φ hφ ha hp htp g))⁻¹ *
        (push (classifyingGm K).p (F'.map g') v' * comparisonUnit φ hφ ha' hq htq g') := by
  have e := comparisonUnit_comp φ hφ ha ha' hq hta' htq m g'
  simp only [h] at e
  rw [comparisonUnit_comp φ hφ ha hp hq htp htq g f, hm, map_mul, map_inv, push_push,
    ← Functor.map_comp, h] at e
  rw [map_mul, push_push, ← Functor.map_comp, mul_inv_rev, mul_assoc, eq_inv_mul_iff_mul_eq, e,
    mul_assoc]

section Atlas

variable {V : Over (Spec K)} {ι : Type} (A : ι → (schemePrestack V).toBasedCategory ⥤ᵇ
  N.toBasedCategory)

/-- The points over reduced algebras reached from the family. -/
abbrev IsReachedReduced (q : N.obj) : Prop :=
  _root_.IsReduced (N.p.obj q) ∧
    ∃ (i : ι) (z : (schemePrestack V).obj), Nonempty ((A i).obj z ⟶ q)

/-- A reached point is the target of a morphism over the identity from the family. -/
theorem exists_vertical_reach {q : N.obj}
    (hq : ∃ (i : ι) (z : (schemePrestack V).obj), Nonempty ((A i).obj z ⟶ q)) :
    ∃ (i : ι) (z : (schemePrestack V).obj) (g : (A i).obj z ⟶ q)
      (h : N.p.obj ((A i).obj z) = N.p.obj q), N.p.map g = eqToHom h := by
  obtain ⟨i, z, ⟨g⟩⟩ := hq
  let w : z.1 ⟶ N.p.obj q := eqToHom ((A i).w_obj z).symm ≫ N.p.map g
  let z' : (schemePrestack V).obj := ⟨N.p.obj q, (algSpec K).map w.op ≫ z.2⟩
  let m : z ⟶ z' := CategoryOfElements.homMk z z' w rfl
  have hm : N.p.map ((A i).map m) ≫ eqToHom ((A i).w_obj z') = N.p.map g := by
    refine (congrArg (· ≫ _) (Functor.congr_hom (A i).w m)).trans ?_
    exact eqToHom_conj_cancel ((A i).w_obj z) (N.p.map g) ((A i).w_obj z').symm
  obtain ⟨g', ⟨hg', -⟩, -⟩ := ClassicalPrestack.existsUnique_factor N ((A i).map m) g _ hm
  exact ⟨i, z', g', (A i).w_obj z', hg'⟩

variable [IsSeparated V.hom] [CompactSpace V.left] [IsReduced V.left]
  (htr : ∀ i z, IsTrivialised (F'.obj ((A i).obj z)))

/-- The cocycle of units of the family. -/
def atlasUnit (i : ι) {z z' : (schemePrestack V).obj} (hz : _root_.IsReduced z.1)
    (hz' : _root_.IsReduced z'.1) (m : z ⟶ z') : z'.1ˣ :=
  unitMap (eqToHom ((F'.w_obj ((A i).obj z')).trans ((A i).w_obj z')))
    (comparisonUnit φ hφ (((A i).w_obj z).symm ▸ hz : _root_.IsReduced (N.p.obj ((A i).obj z)))
      (((A i).w_obj z').symm ▸ hz' : _root_.IsReduced (N.p.obj ((A i).obj z'))) (htr i z')
      ((A i).map m))

omit [IsSeparated V.hom] [CompactSpace V.left] [IsReduced V.left] in
/-- The cocycle of the family is a cocycle. -/
theorem atlasUnit_comp (i : ι) {z z' z'' : (schemePrestack V).obj} (hz : _root_.IsReduced z.1)
    (hz' : _root_.IsReduced z'.1) (hz'' : _root_.IsReduced z''.1) (m : z ⟶ z') (m' : z' ⟶ z'') :
    atlasUnit φ hφ A htr i hz hz'' (m ≫ m') =
      unitMap m'.val (atlasUnit φ hφ A htr i hz hz' m) * atlasUnit φ hφ A htr i hz' hz'' m' := by
  simp only [atlasUnit, Functor.map_comp]
  rw [comparisonUnit_comp φ hφ _ (((A i).w_obj z').symm ▸ hz') _ (htr i z') _, map_mul]
  congr 1
  refine unitMap_eqToHom_comm _ _ ?_ _
  refine (baseOf_map F' _).trans ?_
  rw [show N.p.map ((A i).map m') = _ from Functor.congr_hom (A i).w m']
  simp
  rfl

/-- The cocycle of the family on the points of the scheme. -/
abbrev atlasCocycle (i : ι) {R S : CommAlgCat.{u} K} (hR : _root_.IsReduced R)
    (hS : _root_.IsReduced S) (p : AlgPoint V R) (h : R ⟶ S) : Sˣ :=
  atlasUnit φ hφ A htr i (z := ⟨R, p⟩) (z' := ⟨S, p.map h⟩) hR hS
    (CategoryOfElements.homMk _ _ h rfl)

omit [IsSeparated V.hom] [CompactSpace V.left] [IsReduced V.left] in
/-- The cocycle of the family on the points of the scheme is a cocycle. -/
theorem atlasCocycle_comp (i : ι) {R S T : CommAlgCat.{u} K} (hR : _root_.IsReduced R)
    (hS : _root_.IsReduced S) (hT : _root_.IsReduced T) (p : AlgPoint V R) (h : R ⟶ S)
    (h' : S ⟶ T) :
    atlasCocycle φ hφ A htr i hR hT p (h ≫ h') =
      unitMap h' (atlasCocycle φ hφ A htr i hR hS p h) *
        atlasCocycle φ hφ A htr i hS hT (p.map h) h' := by
  let z₀ : (schemePrestack V).obj := ⟨R, p⟩
  let z₁ : (schemePrestack V).obj := ⟨S, p.map h⟩
  let z₂ : (schemePrestack V).obj := ⟨T, (p.map h).map h'⟩
  let m : z₀ ⟶ z₁ := CategoryOfElements.homMk _ _ h rfl
  let m' : z₁ ⟶ z₂ := CategoryOfElements.homMk _ _ h' rfl
  have key : ∀ (q : AlgPoint V T) (e : (p.map h).map h' = q) (e' : p.map (h ≫ h') = q),
      atlasUnit φ hφ A htr i (z := ⟨R, p⟩) (z' := ⟨T, q⟩) hR hT
          (CategoryOfElements.homMk _ _ (h ≫ h') e') =
        atlasUnit φ hφ A htr i hR hT (m ≫ m') := fun q e e' => by
    subst e
    rfl
  exact (key _ (p.map_map h h') rfl).trans (atlasUnit_comp φ hφ A htr i hR hS hT m m')

/-- **The cocycle of the family is a coboundary.** -/
theorem exists_atlasUnit_eq (i : ι) :
    ∃ u : ∀ z : (schemePrestack V).obj, _root_.IsReduced z.1 → z.1ˣ,
      ∀ {z z' : (schemePrestack V).obj} (hz : _root_.IsReduced z.1) (hz' : _root_.IsReduced z'.1)
        (m : z ⟶ z'),
        atlasUnit φ hφ A htr i hz hz' m = (unitMap m.val (u z hz))⁻¹ * u z' hz' := by
  obtain ⟨u, hu⟩ := exists_unit_coboundary (k := ↑K) (X := V)
    (fun {R S} hR hS p h => atlasCocycle φ hφ A htr i hR hS p h)
    (fun {R S T} hR hS hT p h h' => atlasCocycle_comp φ hφ A htr i hR hS hT p h h')
  refine ⟨fun z hz => @u z.1 hz z.2, fun {z z'} hz hz' m => ?_⟩
  obtain ⟨R, p⟩ := z
  obtain ⟨S, q⟩ := z'
  obtain ⟨h, hq⟩ := m
  change R ⟶ S at h
  change AlgPoint.map p h = q at hq
  subst hq
  exact @hu R S hz hz' p h

/-- The unit of the algebra of a point of the family moved to that of its value. -/
abbrev valueUnit (i : ι) (z : (schemePrestack V).obj) (r : z.1ˣ) :
    ((classifyingGm K).p.obj (F'.obj ((A i).obj z)))ˣ :=
  unitMap (eqToHom ((F'.w_obj ((A i).obj z)).trans ((A i).w_obj z)).symm) r

omit [IsSeparated V.hom] [CompactSpace V.left] [IsReduced V.left] in
include hloop in
/-- Morphisms between values of one map of the family have coboundaries as comparison units. -/
theorem comparisonUnit_atlas_hom
    (u : ∀ (_ : ι) (z : (schemePrestack V).obj), _root_.IsReduced z.1 → z.1ˣ)
    (hu : ∀ (i : ι) {z z' : (schemePrestack V).obj} (hz : _root_.IsReduced z.1)
      (hz' : _root_.IsReduced z'.1) (m : z ⟶ z'),
      atlasUnit φ hφ A htr i hz hz' m = (unitMap m.val (u i z hz))⁻¹ * u i z' hz')
    {j j' : ι} {w w' : (schemePrestack V).obj} (hw : _root_.IsReduced w.1)
    (hw' : _root_.IsReduced w'.1) (hAw : _root_.IsReduced (N.p.obj ((A j).obj w)))
    (hAw' : _root_.IsReduced (N.p.obj ((A j').obj w'))) (m : (A j).obj w ⟶ (A j').obj w')
    (m₀ : w ⟶ w') (hj : j = j')
    (hm : N.p.map m = eqToHom ((A j).w_obj w) ≫ m₀.val ≫ eqToHom ((A j').w_obj w').symm) :
    comparisonUnit φ hφ hAw hAw' (htr j' w') m =
      (push (classifyingGm K).p (F'.map m) (valueUnit (F' := F') A j w (u j w hw)))⁻¹ *
        valueUnit (F' := F') A j' w' (u j' w' hw') := by
  subst hj
  have hm₁ : N.p.map ((A j).map m₀) = N.p.map m :=
    (Functor.congr_hom (A j).w m₀).trans hm.symm
  obtain ⟨a, ⟨ha, hma⟩, -⟩ := ClassicalPrestack.existsUnique_factor N _ m (𝟙 _)
    ((Category.comp_id _).trans hm₁)
  have hcm : comparisonUnit φ hφ hAw hAw' (htr j w') m =
      comparisonUnit φ hφ hAw hAw' (htr j w') ((A j).map m₀) := by
    subst hma
    rw [comparisonUnit_comp φ hφ hAw hAw' hAw' (htr j w') (htr j w'),
      comparisonUnit_vertical φ hφ hloop hAw' _ a ha, mul_one,
      UnitCocycle.push_id (baseOf_map_vertical F' ha)]
  rw [hcm]
  refine (unitMap_eqToHom_symm ((F'.w_obj _).trans ((A j).w_obj w')) _).symm.trans ?_
  refine (congrArg (unitMap _) (hu j hw hw' m₀)).trans ?_
  rw [map_mul, map_inv]
  refine congrArg (fun t => t⁻¹ * valueUnit (F' := F') A j w' (u j w' hw')) ?_
  refine unitMap_eqToHom_comm ((F'.w_obj _).trans ((A j).w_obj w)).symm
    ((F'.w_obj _).trans ((A j).w_obj w')).symm ?_ _
  rw [baseOf_map, hm]
  simp
  exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
    (Category.comp_id _))).symm

variable (hA : ∀ {i i' : ι} {z z' : (schemePrestack V).obj} [Nontrivial z'.1]
  (m : (A i).obj z ⟶ (A i').obj z'), i = i' ∧ ∃ m₀ : z ⟶ z',
    N.p.map m = eqToHom ((A i).w_obj z) ≫ m₀.val ≫ eqToHom ((A i').w_obj z').symm)

include φ hφ htr hloop hA in
/-- **Pointwise isomorphisms give natural ones on the reduced points reached from the family.** -/
theorem exists_natural_of_atlas :
    ∃ η : ∀ q, IsReachedReduced A q → (F.obj q ⟶ F'.obj q),
      (∀ q hq, (classifyingGm K).p.map (η q hq) =
        eqToHom ((F.w_obj q).trans (F'.w_obj q).symm)) ∧
      ∀ {p q : N.obj} (hp : IsReachedReduced A p) (hq : IsReachedReduced A q) (f : p ⟶ q),
        F.map f ≫ η q hq = η p hp ≫ F'.map f := by
  choose u hu using exists_atlasUnit_eq φ hφ A htr
  choose i z g hg hgm using fun (q : N.obj) (hq : IsReachedReduced A q) =>
    exists_vertical_reach A hq.2
  have hz : ∀ q hq, _root_.IsReduced (z q hq).1 := fun q hq => by
    have e : N.p.obj q = (z q hq).1 := (hg q hq).symm.trans ((A _).w_obj _)
    rw [← e]
    exact hq.1
  have hAz : ∀ q hq, _root_.IsReduced (N.p.obj ((A (i q hq)).obj (z q hq))) := fun q hq => by
    rw [hg q hq]
    exact hq.1
  have ht : ∀ q, IsReachedReduced A q → IsTrivialised (F'.obj q) := fun q hq =>
    (htr _ _).of_hom (F'.map (g q hq))
  refine exists_natural_of_coboundary φ hφ (Q := IsReachedReduced A) (fun q hq => And.left hq) ht
    (fun q hq => push (classifyingGm K).p (F'.map (g q hq)) (valueUnit A (i q hq) (z q hq)
        (u (i q hq) (z q hq) (hz q hq))) *
      comparisonUnit φ hφ (hAz q hq) hq.1 (ht q hq) (g q hq))
    fun {p q} hp hq f => ?_
  rcases subsingleton_or_nontrivial (z q hq).1 with h₀ | h₀
  · have : Subsingleton ((classifyingGm K).p.obj (F'.obj q)) := by
      rw [F'.w_obj q, ← hg q hq, (A (i q hq)).w_obj]
      exact h₀
    exact Units.ext (Subsingleton.elim _ _)
  have : IsIso (N.p.map (g q hq)) := by rw [hgm q hq]; infer_instance
  have := N.isStronglyCocartesian (g q hq)
  have : IsIso (g q hq) :=
    Functor.IsStronglyCocartesian.isIso_of_base_isIso N.p (N.p.map (g q hq)) (g q hq)
  obtain ⟨m, hm⟩ : ∃ m : (A (i p hp)).obj (z p hp) ⟶ (A (i q hq)).obj (z q hq),
      m ≫ g q hq = g p hp ≫ f :=
    ⟨(g p hp ≫ f) ≫ inv (g q hq), by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  obtain ⟨hi, m₀, hm₀⟩ := hA m
  exact comparisonUnit_eq_of_square φ hφ (hAz p hp) (hAz q hq) hp.1 hq.1 (htr _ _) (ht p hp)
    (ht q hq) hm (comparisonUnit_atlas_hom φ hφ hloop A htr u hu (hz p hp) (hz q hq)
      (hAz p hp) (hAz q hq) m m₀ hi hm₀)

end Atlas

end LanglandsSpectral.RK1

end
