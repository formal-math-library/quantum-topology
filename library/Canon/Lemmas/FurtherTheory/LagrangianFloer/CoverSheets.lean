/-
Pull back of odd cochains along maps of covers with sheets.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OpenPullback
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Cochains.SheetCovers
import Canon.Lemmas.Homology.ConeFunctor

/-!
# Sheets of double covers and pull back

If two double covers have sections which correspond under a map, then pull back of odd cochains is
pull back of the cochains of the bases.  So pull back of the cones of odd cochains is a
quasi-isomorphism if the map of the bases is a homotopy equivalence over the values of the function.
-/

open CategoryTheory Limits TopologicalSpace Opposite CochainComplex AlgebraicTopology

noncomputable section

namespace FurtherTheory.LagrangianFloer

open FarTopology.SkeinFloer (spaceOver spaceOverMap mapOver IsSheet IsOddPartInclusion sheetEquiv
  homologyMap_sheetEquiv isOddPartInclusion_oddInclusion logLocus logLocusMap oddPartNat
  oddPartNat_oddPartMap spaceOverRestrict oddPartRes_comp_oddInclusion cochainFunctor)

/-- A map of odd parts of two covers with sheets is a quasi-isomorphism if the map of the sheets is
bijective on cohomology. -/
theorem quasiIso_of_isSheet {k : Type} [Field k] {E B E' B' : TopCat.{0}} {p : E ⟶ B} {τ : E ⟶ E}
    {s : B ⟶ E} {p' : E' ⟶ B'} {τ' : E' ⟶ E'} {s' : B' ⟶ E'} (h : IsSheet p τ s)
    (h' : IsSheet p' τ' s') {K K' : CochainComplex (ModuleCat.{0} k) ℤ}
    {ι : K ⟶ (cochainFunctor k).obj (op E)} {ι' : K' ⟶ (cochainFunctor k).obj (op E')}
    (hι : IsOddPartInclusion τ ι) (hι' : IsOddPartInclusion τ' ι') {g : E' ⟶ E} {g₀ : B' ⟶ B}
    (hg : s' ≫ g = g₀ ≫ s) {m : K ⟶ K'} (hm : m ≫ ι' = ι ≫ (cochainFunctor k).map g.op)
    (hb : ∀ n, Function.Bijective (singularCohomologyB.map k k n g₀.hom)) : QuasiIso m := by
  refine ⟨fun j => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  rcases lt_or_ge j 0 with hj | hj
  · have h₁ := ModuleCat.subsingleton_of_isZero (h.isZero_homology_of_neg hι hj)
    have h₂ := ModuleCat.subsingleton_of_isZero (h'.isZero_homology_of_neg hι' hj)
    exact ⟨fun a b _ => h₁.elim a b, fun b => ⟨0, h₂.elim _ b⟩⟩
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := ⟨j.toNat, by omega⟩
    have e : ⇑(HomologicalComplex.homologyMap m (n : ℤ)) =
        sheetEquiv h' hι' n ∘ singularCohomologyB.map k k n g₀.hom ∘ (sheetEquiv h hι n).symm :=
      funext fun a => by
        obtain ⟨c, rfl⟩ := (sheetEquiv h hι n).surjective a
        exact (homologyMap_sheetEquiv h hι h' hι' g g₀ hg m hm n c).trans (congrArg (fun c =>
          sheetEquiv h' hι' n (singularCohomologyB.map k k n g₀.hom c))
            ((sheetEquiv h hι n).symm_apply_apply c).symm)
    rw [e]
    exact (sheetEquiv h' hι' n).bijective.comp ((hb n).comp (sheetEquiv h hι n).symm.bijective)

section Cover

variable {U : TopCat.{0}} {q : Over U}

/-- The endomorphism `τ` of a space over `U` exchanges the two points of every fibre. -/
structure ExchangesSheets (τ : q ⟶ q) : Prop where
  apply_apply : ∀ y, τ.left (τ.left y) = y
  apply_ne : ∀ y, τ.left y ≠ y
  eq_or_eq : ∀ y z, q.hom y = q.hom z → y = z ∨ y = τ.left z

/-- The exchange of the sheets of a double cover exchanges its sheets. -/
theorem exchangesSheets_coverSwap {B Q : Type} [TopologicalSpace B] [TopologicalSpace Q] {p : Q → B}
    (hp : IsDoubleCovering p) : ExchangesSheets (coverSwap hp) where
  apply_apply := hp.otherPoint_otherPoint
  apply_ne := hp.otherPoint_ne
  eq_or_eq _ z h := or_iff_not_imp_left.2 fun hyz =>
    Set.eq_of_ne_of_ncard_preimage_eq_two hp.2 hyz h (hp.otherPoint_ne z) (hp.apply_otherPoint z)

/-- A double cover is surjective. -/
theorem surjective_of_isDoubleCovering {B Q : Type} [TopologicalSpace B] [TopologicalSpace Q]
    {p : Q → B} (hp : IsDoubleCovering p) : Function.Surjective p := fun u =>
  Set.nonempty_of_ncard_ne_zero (s := p ⁻¹' {u}) (by rw [hp.2]; norm_num)

variable {τ : q ⟶ q} (hτ : ExchangesSheets τ) {W : Opens U} (s : C(W, q.left))
  (hs : ∀ u, q.hom (s u) = u.1)

/-- The projection of the part of a space over an open set. -/
def spaceOverProj (q : Over U) (W : Opens U) : spaceOver q W ⟶ TopCat.of W :=
  TopCat.ofHom ⟨fun e => ⟨q.hom e.1, e.2⟩, by fun_prop⟩

/-- A section over an open set. -/
def spaceOverSection : TopCat.of W ⟶ spaceOver q W :=
  TopCat.ofHom ⟨fun u => ⟨s u, show q.hom (s u) ∈ W from (hs u).symm ▸ u.2⟩, by fun_prop⟩

include hτ in
/-- A section chooses a sheet. -/
theorem isSheet_spaceOverSection (ht : T2Space (spaceOver q W)) :
    IsSheet (spaceOverProj q W) (mapOver τ W) (spaceOverSection s hs) where
  t2 := ht
  section_proj := TopCat.ext fun u => Subtype.ext (hs u)
  deck_proj := TopCat.ext fun e => Subtype.ext (ConcreteCategory.congr_hom (Over.w τ) e.1)
  deck_deck := TopCat.ext fun e => Subtype.ext (hτ.apply_apply e.1)
  cover e := (hτ.eq_or_eq _ _ (hs ⟨q.hom e.1, e.2⟩).symm).imp Subtype.ext Subtype.ext
  free u h := hτ.apply_ne (s u) (congrArg Subtype.val h)

variable (f : U → ℂ)

/-- The projection of the pulled back cover to the logarithms. -/
def logCoverProj (q : Over U) (W : Opens U) :
    spaceOver ((logCover f).obj q) W ⟶ TopCat.of (logLocus f (W : Set U)) :=
  TopCat.ofHom ⟨fun e => ⟨(q.hom e.1.1.1, e.1.1.2), e.2, e.1.2⟩, by fun_prop⟩

/-- A section over an open set, on the logarithms. -/
def logCoverSection : TopCat.of (logLocus f (W : Set U)) ⟶ spaceOver ((logCover f).obj q) W :=
  TopCat.ofHom ⟨fun z => ⟨⟨(s ⟨z.1.1, z.2.1⟩, z.1.2),
    z.2.2.trans (congrArg f (hs ⟨z.1.1, z.2.1⟩).symm)⟩,
      show q.hom (s ⟨z.1.1, z.2.1⟩) ∈ W from (hs ⟨z.1.1, z.2.1⟩).symm ▸ z.2.1⟩, by fun_prop⟩

include hτ in
/-- A section chooses a sheet of the pulled back cover. -/
theorem isSheet_logCoverSection (ht : T2Space (spaceOver q W)) :
    IsSheet (logCoverProj f q W) (mapOver ((logCover f).map τ) W) (logCoverSection s hs f) where
  t2 :=
    have : T2Space ((Opens.map q.hom).obj W) := ht
    T2Space.of_injective_continuous (f := fun e : spaceOver ((logCover f).obj q) W =>
      ((⟨e.1.1.1, e.2⟩ : (Opens.map q.hom).obj W), e.1.1.2)) (fun a b h => Subtype.ext (Subtype.ext
        (Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2) h)))) (by fun_prop)
  section_proj := TopCat.ext fun z => Subtype.ext (Prod.ext (hs ⟨z.1.1, z.2.1⟩) rfl)
  deck_proj := TopCat.ext fun e =>
    Subtype.ext (Prod.ext (ConcreteCategory.congr_hom (Over.w τ) e.1.1.1) rfl)
  deck_deck := TopCat.ext fun e =>
    Subtype.ext (Subtype.ext (Prod.ext (hτ.apply_apply e.1.1.1) rfl))
  cover e := (hτ.eq_or_eq _ _ (hs ⟨q.hom e.1.1.1, e.2⟩).symm).imp
    (fun h => Subtype.ext (Subtype.ext (Prod.ext h rfl)))
    fun h => Subtype.ext (Subtype.ext (Prod.ext h rfl))
  free z h := hτ.apply_ne (s ⟨z.1.1, z.2.1⟩) (congrArg (fun e => e.1.1.1) h)

end Cover

section Contraction

variable {k : Type} [Field k] {U U' : TopCat.{0}} {G : U' ⟶ U} {W : Opens U} {W' : Opens U'}
  (hW : Set.MapsTo G W' W) {q : Over U} {τ : q ⟶ q} {q' : Over U'} {τ' : q' ⟶ q'}
  (m : (Over.map G).obj q' ⟶ q) (hm : (Over.map G).map τ' ≫ m = m ≫ τ) {f : U → ℂ} {f' : U' → ℂ}
  (hf : ∀ u, f' u = f (G u)) (hτ : ExchangesSheets τ) (hτ' : ExchangesSheets τ')
  (s : C(W, q.left)) (hs : ∀ u, q.hom (s u) = u.1) (s' : C(W', q'.left))
  (hs' : ∀ u, q'.hom (s' u) = u.1) (hm' : ∀ v : W', m.left (s' v) = s ⟨G v, hW v.2⟩)
  (ht : T2Space (spaceOver q W)) (ht' : T2Space (spaceOver q' W'))

include hτ hτ' hs hs' hm' ht ht' in
/-- Pull back of cones of odd cochains is a quasi-isomorphism if the maps of the bases and of the
logarithms are bijective on cohomology. -/
theorem quasiIso_logConePullback
    (h₁ : ∀ n, Function.Bijective (singularCohomologyB.map k k n
      (⟨fun v => ⟨G v, hW v.2⟩, by fun_prop⟩ : C(W', W))))
    (h₂ : ∀ n, Function.Bijective (singularCohomologyB.map k k n
      (logLocusMap G.hom hW fun u _ => hf u :
        C(logLocus f' (W' : Set U'), logLocus f (W : Set U))))) :
    QuasiIso (logConePullback k hW m hm hf) := by
  have q₁ : QuasiIso (oddPullback k hW m hm) :=
    quasiIso_of_isSheet (isSheet_spaceOverSection hτ s hs ht)
      (isSheet_spaceOverSection hτ' s' hs' ht') (isOddPartInclusion_oddInclusion _ _ _)
      (isOddPartInclusion_oddInclusion _ _ _) (g := spaceOverMap G hW m)
      (g₀ := TopCat.ofHom ⟨fun v => ⟨G v, hW v.2⟩, by fun_prop⟩)
      (TopCat.ext fun v => Subtype.ext (hm' v)) (oddPullback_ι k hW m hm) h₁
  have q₂ : QuasiIso (oddPullback k hW (logCoverMap hf m) (logCoverMap_comm hf m hm)) :=
    quasiIso_of_isSheet (isSheet_logCoverSection hτ s hs f ht)
      (isSheet_logCoverSection hτ' s' hs' f' ht') (isOddPartInclusion_oddInclusion _ _ _)
      (isOddPartInclusion_oddInclusion _ _ _) (g := spaceOverMap G hW (logCoverMap hf m))
      (g₀ := TopCat.ofHom (logLocusMap G.hom hW fun u _ => hf u))
      (TopCat.ext fun v => Subtype.ext (Subtype.ext (Prod.ext (hm' _) rfl)))
      (oddPullback_ι k hW _ _) h₂
  exact DerivedCategory.quasiIso_mappingCone_map _ _ _ _ _

include hτ hτ' hs hs' hm' ht ht' in
/-- **Pull back of cones of odd cochains is a quasi-isomorphism if the fibres of the map of bases
can be contracted.** -/
theorem quasiIso_logConePullback_of_contraction (r : C(W, W')) (hr : ∀ u, G (r u) = u.1)
    (H : C(unitInterval × W', W')) (h₀ : ∀ v, H (0, v) = v)
    (h₁ : ∀ v, H (1, v) = r ⟨G v, hW v.2⟩) (hH : ∀ t v, G (H (t, v)) = G v) :
    QuasiIso (logConePullback k hW m hm hf) := by
  let g : C(W', W) := ⟨fun v => ⟨G v, hW v.2⟩, by fun_prop⟩
  let e : ContinuousMap.HomotopyEquiv W' W := {
    toFun := g
    invFun := r
    left_inv := .symm ⟨⟨H, h₀, h₁⟩⟩
    right_inv := by
      rw [show g.comp r = ContinuousMap.id _ from ContinuousMap.ext fun u => Subtype.ext (hr u)] }
  let l : C(logLocus f' (W' : Set U'), logLocus f (W : Set U)) :=
    logLocusMap G.hom hW fun u _ => hf u
  let r' : C(logLocus f (W : Set U), logLocus f' (W' : Set U')) :=
    ⟨fun z => ⟨(r ⟨z.1.1, z.2.1⟩, z.1.2), (r ⟨z.1.1, z.2.1⟩).2,
      z.2.2.trans ((hf _).trans (congrArg f (hr ⟨z.1.1, z.2.1⟩))).symm⟩, by fun_prop⟩
  let H' : C(unitInterval × logLocus f' (W' : Set U'), logLocus f' (W' : Set U')) :=
    ⟨fun z => ⟨(H (z.1, ⟨z.2.1.1, z.2.2.1⟩), z.2.1.2), (H (z.1, ⟨z.2.1.1, z.2.2.1⟩)).2,
      z.2.2.2.trans ((hf _).trans
        ((congrArg f (hH z.1 ⟨z.2.1.1, z.2.2.1⟩)).symm.trans (hf _).symm))⟩, by fun_prop⟩
  let e' : ContinuousMap.HomotopyEquiv (logLocus f' (W' : Set U')) (logLocus f (W : Set U)) := {
    toFun := l
    invFun := r'
    left_inv := .symm ⟨⟨H', fun z => Subtype.ext (Prod.ext (congrArg Subtype.val (h₀ _)) rfl),
      fun z => Subtype.ext (Prod.ext (congrArg Subtype.val (h₁ _)) rfl)⟩⟩
    right_inv := by
      rw [show l.comp r' = ContinuousMap.id _ from
        ContinuousMap.ext fun z => Subtype.ext (Prod.ext (hr _) rfl)] }
  exact quasiIso_logConePullback hW m hm hf hτ hτ' s hs s' hs' hm' ht ht'
    (fun n => (singularCohomologyB.equivOfHomotopyEquiv k k n e).bijective)
    fun n => (singularCohomologyB.equivOfHomotopyEquiv k k n e').bijective

end Contraction

end FurtherTheory.LagrangianFloer

end
