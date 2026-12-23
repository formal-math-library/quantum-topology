import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherFusion.Ribbon.Regions.BundleIso

/-!
# The groupoid of the bundles of framed maps

The bundles over the interval of the framed maps from a family of regions to a region, in families
over simplices, and their isomorphisms that are the identity on the special fibre and at time `1`
form a simplicial groupoid. Its nerve does not depend on the degree, up to weak equivalence, because
isomorphisms slide to identities.

## Main definitions

* `HigherFusion.Region.bundleNerve R K E`: the nerve, a bisimplicial set.

## Main results

* `HigherFusion.Region.isWeakEquivalence_bundleNerve_map`
-/

open CategoryTheory Simplicial Opposite HigherBord MonoidalCategory Set

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (simplex line IsSmooth)

section Chains

variable {P Q : ParameterSpace} {D M : Region P} {n : ℕ} {f : Fin (n + 1) → Map D M}
  {h : Fin (n + 1) → Fin (n + 1) → (P.prod line).Space → Fin 3 → ℝ}
  {H : Fin (n + 1) → Fin (n + 1) → (P.prod line).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}

/-- Compatible isomorphisms of bundles pull back along smooth maps of the parameters. -/
theorem IsBundleChain.pull (hc : IsBundleChain f h H) {g : Q.Point → P.Point} (hg : IsSmooth g) :
    IsBundleChain (fun i => (f i).pull g hg) (fun i j x => h i j (x.1, g x.2.1, x.2.2))
      fun i j x => H i j (x.1, g x.2.1, x.2.2) where
  isFramedMap i j := Map.isFramedMap_pull (P := Q.prod line) (Q := P.prod line)
    ⟨_, _, _, hc.isFramedMap i j⟩ (g := Prod.map g id)
    ((ContDiff.comp (g := fun v => P.vec (g (Q.retract v))) hg contDiff_fst).prodMk contDiff_snd)
  refl i _ hx := hc.refl i _ hx
  trans i j k _ hx := hc.trans i j k _ hx
  generic i j _ hx := hc.generic i j _ hx
  special i j _ hx := hc.special i j _ hx

/-- Some of the bundles with their isomorphisms. -/
theorem IsBundleChain.comp_right (hc : IsBundleChain f h H) {m : ℕ}
    (θ : Fin (m + 1) → Fin (n + 1)) :
    IsBundleChain (fun i => f (θ i)) (fun i j => h (θ i) (θ j)) fun i j => H (θ i) (θ j) where
  isFramedMap i j := hc.isFramedMap (θ i) (θ j)
  refl i := hc.refl (θ i)
  trans i j k := hc.trans (θ i) (θ j) (θ k)
  generic i j := hc.generic (θ i) (θ j)
  special i j := hc.special (θ i) (θ j)

/-- The identity of the bundle of a framed map. -/
theorem isBundleChain_id (f : Map D M) : IsBundleChain (fun _ : Fin 1 => f)
    (fun _ _ => (Map.id (resolution D f.U)).ψ) fun _ _ => (Map.id (resolution D f.U)).frame where
  isFramedMap _ _ := (Map.id (resolution D f.U)).isFramedMap
  refl _ x hx := ⟨Map.id_ψ hx, Map.id_frame hx⟩
  trans _ _ _ x hx := by
    rw [Map.id_ψ hx]
    exact ⟨Map.id_ψ hx, fun u => by rw [Map.id_frame hx, mul_one]⟩
  generic _ _ x hx :=
    have h : (x.1, x.2, (1 : ℝ)) ∈ (resolution D f.U).space :=
      ⟨hx, ⟨zero_le_one, le_rfl⟩, fun h => absurd h one_ne_zero⟩
    ⟨Map.id_ψ h, Map.id_frame h⟩
  special _ _ x hx := by
    have h : (x.1, x.2, (0 : ℝ)) ∈ (resolution D f.U).space :=
      ⟨f.subset hx, ⟨le_rfl, zero_le_one⟩, fun _ => hx⟩
    rw [Map.id_ψ h]
    exact ⟨rfl, fun u => by rw [Map.id_frame h, mul_one]⟩

/-- Isomorphisms of the bundles of framed maps with the same sets, maps and frames. -/
theorem IsBundleChain.of_eq (hc : IsBundleChain f h H) {D' M' : Region P} (hD : D' = D)
    (hM : M' = M) {f' : Fin (n + 1) → Map D' M'} (hU : ∀ i, (f' i).U = (f i).U)
    (hψ : ∀ i, (f' i).ψ = (f i).ψ) (hF : ∀ i, (f' i).frame = (f i).frame) :
    IsBundleChain f' h H := by
  subst hD hM
  obtain rfl : f' = f := funext fun i => Map.ext (hU i) (hψ i) (hF i)
  exact hc

end Chains

variable {l m n p q r : ℕ}

/-- A simplex of degree `n` in the nerve of the groupoid of bundles, over a simplex of parameters:
`n + 1` framed maps and compatible isomorphisms of their bundles. -/
@[ext]
structure BundleSimplex (R : Region (simplex l)) (K : Region (simplex 0)) (E : ParameterSpace)
    (n p : ℕ) where
  /-- The operator on the parameters. -/
  param : Fin (p + 1) →o Fin (l + 1)
  /-- The open parts of the framed maps. -/
  U : Fin (n + 1) → Set ((simplex p).prod E).Space
  /-- The framed maps. -/
  ψ : Fin (n + 1) → ((simplex p).prod E).Space → Fin 3 → ℝ
  /-- Their homotopies of frames. -/
  frame : Fin (n + 1) → ((simplex p).prod E).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  /-- The isomorphisms of the bundles. -/
  iso : Fin (n + 1) → Fin (n + 1) → (((simplex p).prod E).prod line).Space → Fin 3 → ℝ
  /-- Their homotopies of frames. -/
  isoFrame : Fin (n + 1) → Fin (n + 1) → (((simplex p).prod E).prod line).Space → unitInterval →
    Matrix (Fin 3) (Fin 3) ℝ
  isFramedMap : ∀ i, IsFramedMap (R.pull (overSimplex E param))
    (K.pull (overSimplex E (OrderHom.const _ 0))) (U i) (ψ i) (frame i)
  isBundleChain : IsBundleChain (fun i => ⟨U i, ψ i, frame i, isFramedMap i⟩) iso isoFrame

variable (R : Region (simplex l)) (K : Region (simplex 0)) (E : ParameterSpace)

namespace BundleSimplex

variable {R K E}

/-- The restriction along an operator of the parameters. -/
def restrict (α : Fin (q + 1) →o Fin (p + 1)) (a : BundleSimplex R K E n p) :
    BundleSimplex R K E n q where
  param := a.param.comp α
  U i := {x | (x.1, mapParam E α x.2) ∈ a.U i}
  ψ i x := a.ψ i (x.1, mapParam E α x.2)
  frame i x := a.frame i (x.1, mapParam E α x.2)
  iso i j x := a.iso i j (x.1, mapParam E α x.2.1, x.2.2)
  isoFrame i j x := a.isoFrame i j (x.1, mapParam E α x.2.1, x.2.2)
  isFramedMap i := ((MapSimplex.mk a.param _ _ _ (a.isFramedMap i)).restrict α).isFramedMap
  isBundleChain := (a.isBundleChain.pull (isSmooth_mapParam E α)).of_eq
    (congrArg R.pull (overSimplex_comp E a.param α))
    (congrArg K.pull (overSimplex_comp E (OrderHom.const _ 0) α)) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl

/-- The restriction along an operator of the nerve. -/
def reindex (θ : Fin (m + 1) →o Fin (n + 1)) (a : BundleSimplex R K E n p) :
    BundleSimplex R K E m p where
  param := a.param
  U i := a.U (θ i)
  ψ i := a.ψ (θ i)
  frame i := a.frame (θ i)
  iso i j := a.iso (θ i) (θ j)
  isoFrame i j := a.isoFrame (θ i) (θ j)
  isFramedMap i := a.isFramedMap (θ i)
  isBundleChain := a.isBundleChain.comp_right θ

/-- Restriction along the identity changes nothing. -/
theorem restrict_id (a : BundleSimplex R K E n p) : a.restrict OrderHom.id = a := by
  have h : ∀ s : ((simplex p).prod E).Point, mapParam E OrderHom.id s = s := fun s =>
    Prod.ext (ExtSimplex.map_id s.1) rfl
  refine BundleSimplex.ext rfl ?_ ?_ ?_ ?_ ?_
  · exact funext fun i => Set.ext fun x => iff_of_eq (congrArg (fun s => (x.1, s) ∈ a.U i) (h x.2))
  · exact funext fun i => funext fun x => congrArg (fun s => a.ψ i (x.1, s)) (h x.2)
  · exact funext fun i => funext fun x => congrArg (fun s => a.frame i (x.1, s)) (h x.2)
  · exact funext fun i => funext fun j => funext fun x =>
      congrArg (fun s => a.iso i j (x.1, s, x.2.2)) (h x.2.1)
  · exact funext fun i => funext fun j => funext fun x =>
      congrArg (fun s => a.isoFrame i j (x.1, s, x.2.2)) (h x.2.1)

/-- Restriction in two steps is restriction along the composite. -/
theorem restrict_comp (α : Fin (q + 1) →o Fin (p + 1)) (β : Fin (r + 1) →o Fin (q + 1))
    (a : BundleSimplex R K E n p) : a.restrict (α.comp β) = (a.restrict α).restrict β := by
  have h : ∀ s : ((simplex r).prod E).Point, mapParam E (α.comp β) s =
      mapParam E α (mapParam E β s) := fun s => Prod.ext (ExtSimplex.map_comp β α s.1) rfl
  refine BundleSimplex.ext rfl ?_ ?_ ?_ ?_ ?_
  · exact funext fun i => Set.ext fun x => iff_of_eq (congrArg (fun s => (x.1, s) ∈ a.U i) (h x.2))
  · exact funext fun i => funext fun x => congrArg (fun s => a.ψ i (x.1, s)) (h x.2)
  · exact funext fun i => funext fun x => congrArg (fun s => a.frame i (x.1, s)) (h x.2)
  · exact funext fun i => funext fun j => funext fun x =>
      congrArg (fun s => a.iso i j (x.1, s, x.2.2)) (h x.2.1)
  · exact funext fun i => funext fun j => funext fun x =>
      congrArg (fun s => a.isoFrame i j (x.1, s, x.2.2)) (h x.2.1)

end BundleSimplex

/-- The nerve of the simplicial groupoid of bundles. -/
def bundleNerve : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj N :=
    { obj := fun L => BundleSimplex R K E N.unop.len L.unop.len
      map := fun f => TypeCat.ofHom (BundleSimplex.restrict f.unop.toOrderHom)
      map_id := fun L => by
        ext a : 3
        exact a.restrict_id
      map_comp := fun f g => by
        ext a : 3
        exact a.restrict_comp f.unop.toOrderHom g.unop.toOrderHom }
  map θ :=
    { app := fun _ => TypeCat.ofHom (BundleSimplex.reindex θ.unop.toOrderHom)
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

variable {R K E} in
/-- The bundle of a framed map, with its identity. -/
def MapSimplex.toBundle (a : MapSimplex R K E p) : BundleSimplex R K E 0 p where
  param := a.param
  U _ := a.U
  ψ _ := a.ψ
  frame _ := a.frame
  iso _ _ := (Map.id (resolution (R.pull (overSimplex E a.param)) a.U)).ψ
  isoFrame _ _ := (Map.id (resolution (R.pull (overSimplex E a.param)) a.U)).frame
  isFramedMap _ := a.isFramedMap
  isBundleChain := isBundleChain_id a.toMap

/-- The bundles of framed maps, with their identities. -/
def toBundleNerve : mapSSet R K E ⟶ (bundleNerve R K E).obj (op ⦋0⦌) where
  app _ := TypeCat.ofHom MapSimplex.toBundle
  naturality _ _ f := by
    ext a : 3
    have h := overSimplex_comp E a.param f.unop.toOrderHom
    refine BundleSimplex.ext rfl rfl rfl rfl ?_ ?_
    · exact congrArg (fun g (_ _ : Fin 1) => (Map.id (resolution (R.pull g)
        (a.restrict f.unop.toOrderHom).U)).ψ) h
    · exact congrArg (fun g (_ _ : Fin 1) => (Map.id (resolution (R.pull g)
        (a.restrict f.unop.toOrderHom).U)).frame) h

/-- In degree `0` the nerve consists of the framed maps. -/
theorem isIso_toBundleNerve : IsIso (toBundleNerve R K E) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun L => (isIso_iff_bijective _).2 ⟨?_, fun b => ?_⟩
  · intro a b h
    have h0 : a.toBundle = b.toBundle := h
    exact MapSimplex.ext (congrArg BundleSimplex.param h0) (congrArg (fun c => c.U 0) h0)
      (congrArg (fun c => c.ψ 0) h0) (congrArg (fun c => c.frame 0) h0)
  · let a : MapSimplex R K E L.unop.len := ⟨b.param, b.U 0, b.ψ 0, b.frame 0, b.isFramedMap 0⟩
    have h0 : ∀ i : Fin 1, 0 = i := Subsingleton.elim 0
    refine ⟨a, (BundleSimplex.ext rfl (funext fun i => congrArg b.U (h0 i))
      (funext fun i => congrArg b.ψ (h0 i)) (funext fun i => congrArg b.frame (h0 i))
        (funext fun i => funext fun j => funext fun x => ?_)
          (funext fun i => funext fun j => funext fun x => ?_) : a.toBundle = b)⟩
    all_goals
      obtain rfl := h0 i
      obtain rfl := h0 j
      by_cases hx : x ∈ (resolution (R.pull (overSimplex E a.param)) a.U).space
    · exact (Map.id_ψ hx).trans (b.isBundleChain.refl 0 x hx).1.symm
    · exact ((Map.isFramedMap_id _).eq_zero x hx).1.trans
        ((b.isBundleChain.isFramedMap 0 0).eq_zero x hx).1.symm
    · exact funext fun u => (Map.id_frame hx u).trans ((b.isBundleChain.refl 0 x hx).2 u).symm
    · exact ((Map.isFramedMap_id _).eq_zero x hx).2.trans
        ((b.isBundleChain.isFramedMap 0 0).eq_zero x hx).2.symm

namespace BundleSimplex

variable {R K E}

/-- The framed maps of a chain. -/
abbrev toMap (a : BundleSimplex R K E n p) (i : Fin (n + 1)) :
    Map (R.pull (overSimplex E a.param)) (K.pull (overSimplex E (OrderHom.const _ 0))) :=
  ⟨a.U i, a.ψ i, a.frame i, a.isFramedMap i⟩

/-- Chains with the same open parts and the same values on them and on the resolutions are equal. -/
theorem ext_of_mem {a b : BundleSimplex R K E n p} (hp : a.param = b.param) (hU : a.U = b.U)
    (h : ∀ i, ∀ x ∈ a.U i, a.ψ i x = b.ψ i x ∧ a.frame i x = b.frame i x)
    (h' : ∀ i j, ∀ x ∈ (resolution (R.pull (overSimplex E a.param)) (a.U i)).space,
      a.iso i j x = b.iso i j x ∧ a.isoFrame i j x = b.isoFrame i j x) : a = b := by
  obtain ⟨θ, U, ψ, F, k, G, hf, hk⟩ := a
  obtain ⟨θ', U', ψ', F', k', G', hf', hk'⟩ := b
  obtain rfl : θ = θ' := hp
  obtain rfl : U = U' := hU
  have H : ∀ i x, ψ i x = ψ' i x ∧ F i x = F' i x := fun i x => by
    by_cases hx : x ∈ U i
    · exact h i x hx
    · exact ⟨((hf i).eq_zero x hx).1.trans ((hf' i).eq_zero x hx).1.symm,
        ((hf i).eq_zero x hx).2.trans ((hf' i).eq_zero x hx).2.symm⟩
  have H' : ∀ i j x, k i j x = k' i j x ∧ G i j x = G' i j x := fun i j x => by
    by_cases hx : x ∈ (resolution (R.pull (overSimplex E θ)) (U i)).space
    · exact h' i j x hx
    · have h₁ := (hk.isFramedMap i j).eq_zero x hx
      have h₂ := (hk'.isFramedMap i j).eq_zero x hx
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  exact BundleSimplex.ext rfl rfl (funext fun i => funext fun x => (H i x).1)
    (funext fun i => funext fun x => (H i x).2)
    (funext fun i => funext fun j => funext fun x => (H' i j x).1)
    (funext fun i => funext fun j => funext fun x => (H' i j x).2)

/-- A chain after the slide by the clock. -/
def slide (a : BundleSimplex R K E n p) (β : (Δ[1] : SSet.{0}) _⦋p⦌) : BundleSimplex R K E n p where
  param := a.param
  U i := slideSet (a.toMap 0) (a.toMap i) (a.iso i 0) id fun s => clock β s.1
  ψ := _
  frame := _
  iso := _
  isoFrame := _
  isFramedMap i := isFramedMap_slide (Q := (simplex p).prod E) (g := id)
    (a.isBundleChain.isFramedMap i 0) ((simplex p).prod E).contDiff_vec_retract
    (κ := fun s => clock β s.1) ((contDiff_clock β).comp contDiff_fst)
      fun s => ⟨clock_nonneg β s.1, clock_le_one β s.1⟩
  isBundleChain := a.isBundleChain.slide (Q := (simplex p).prod E) (g := id)
    ((simplex p).prod E).contDiff_vec_retract (κ := fun s => clock β s.1)
    ((contDiff_clock β).comp contDiff_fst) fun s => ⟨clock_nonneg β s.1, clock_le_one β s.1⟩

/-- The framed maps of a slide. -/
theorem slide_of_mem (a : BundleSimplex R K E n p) (β : (Δ[1] : SSet.{0}) _⦋p⦌) {i : Fin (n + 1)}
    {x : ((simplex p).prod E).Space} (hx : x ∈ (a.slide β).U i) :
    (a.slide β).ψ i x = a.ψ 0 (a.iso i 0 (x.1, x.2, clock β x.2.1), x.2) ∧
      (a.slide β).frame i x = fun u => a.frame 0 (a.iso i 0 (x.1, x.2, clock β x.2.1), x.2) u *
        a.isoFrame i 0 (x.1, x.2, clock β x.2.1) u :=
  ⟨indicator_of_mem hx fun x => a.ψ 0 (a.iso i 0 (x.1, x.2, clock β x.2.1), x.2),
    indicator_of_mem hx fun x u => a.frame 0 (a.iso i 0 (x.1, x.2, clock β x.2.1), x.2) u *
      a.isoFrame i 0 (x.1, x.2, clock β x.2.1) u⟩

/-- The isomorphisms of a slide. -/
theorem slide_iso_of_mem (a : BundleSimplex R K E n p) (β : (Δ[1] : SSet.{0}) _⦋p⦌)
    {i : Fin (n + 1)} (j : Fin (n + 1)) {x : (((simplex p).prod E).prod line).Space}
    (hx : x ∈ (resolution (R.pull (overSimplex E a.param)) ((a.slide β).U i)).space) :
    (a.slide β).iso i j x = a.iso i j (slidePoint id (fun s => clock β s.1) x) ∧
      (a.slide β).isoFrame i j x = a.isoFrame i j (slidePoint id (fun s => clock β s.1) x) :=
  ⟨indicator_of_mem hx fun x => a.iso i j (slidePoint id (fun s => clock β s.1) x),
    indicator_of_mem hx fun x => a.isoFrame i j (slidePoint id (fun s => clock β s.1) x)⟩

/-- Slides are natural in operators. -/
theorem slide_restrict (a : BundleSimplex R K E n p) (β : (Δ[1] : SSet.{0}) _⦋p⦌)
    (α : Fin (q + 1) →o Fin (p + 1)) : (a.restrict α).slide
      ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) = (a.slide β).restrict α := by
  have h₁ := congrFun (overSimplex_comp E a.param α)
  have h₂ := clock_map α β
  have hU : ((a.restrict α).slide ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β)).U =
      ((a.slide β).restrict α).U := funext fun i => Set.ext fun y => iff_of_eq (congrArg₂
    (fun s u => ((y.1, s) ∈ R.space ∧ u ∈ Icc 0 1 ∧ (u = 0 → (y.1, mapParam E α y.2) ∈ a.U i)) ∧
      (a.iso i 0 (y.1, mapParam E α y.2, u), mapParam E α y.2) ∈ a.U 0) (h₁ y.2) (h₂ y.2.1))
  refine ext_of_mem rfl hU (fun i x hx => ?_) fun i j x hx => ?_
  · have h := (a.restrict α).slide_of_mem ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) hx
    have h' := a.slide_of_mem β (x := (x.1, mapParam E α x.2)) ((congrFun hU i).le hx)
    rw [h₂] at h
    exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩
  · have h := (a.restrict α).slide_iso_of_mem ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β)
      j hx
    have h' := a.slide_iso_of_mem β (i := i) j (x := (x.1, mapParam E α x.2.1, x.2.2))
      ⟨(congrArg (fun s => (x.1, s) ∈ R.space) (h₁ x.2.1)).mp hx.1, hx.2.1, fun h =>
        (congrFun hU i).le (hx.2.2 h)⟩
    simp only [slidePoint, h₂] at h h'
    exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩

/-- At the first end of the clock the slide changes nothing. -/
theorem slide_zero (a : BundleSimplex R K E n p) :
    a.slide (SSet.stdSimplex.const 1 0 (op ⦋p⦌)) = a := by
  have hU : (a.slide (SSet.stdSimplex.const 1 0 (op ⦋p⦌))).U = a.U := by
    funext i
    refine Set.ext fun y => ⟨fun h => h.1.2.2 (clock_const_zero _), fun h => ?_⟩
    have hy : (y.1, y.2, 0) ∈ (resolution (R.pull (overSimplex E a.param)) (a.U i)).space :=
      ⟨(a.toMap i).subset h, ⟨le_rfl, zero_le_one⟩, fun _ => h⟩
    change (y.1, y.2, clock _ y.2.1) ∈ _ ∧ (a.iso i 0 (y.1, y.2, clock _ y.2.1), y.2) ∈ a.U 0
    rw [clock_const_zero]
    exact ⟨hy, ((a.isBundleChain.isFramedMap i 0).mapsTo _ hy).2.2 rfl⟩
  refine ext_of_mem rfl hU (fun i x hx => ?_) fun i j x hx => ?_
  · have h := a.slide_of_mem _ hx
    rw [clock_const_zero] at h
    have h' := a.isBundleChain.special i 0 x ((congrFun hU i).le hx)
    exact ⟨h.1.trans h'.1, h.2.trans (funext h'.2)⟩
  · have h := a.slide_iso_of_mem _ j hx
    simp only [slidePoint, clock_const_zero, sub_zero, one_mul, add_zero] at h
    exact h

/-- At the second end of the clock all framed maps of the slide are the first one. -/
theorem slide_one (a : BundleSimplex R K E n p) :
    a.slide (SSet.stdSimplex.const 1 1 (op ⦋p⦌)) = a.reindex (OrderHom.const _ 0) := by
  have hD : ∀ i, a.U i ⊆ (R.pull (overSimplex E a.param)).space := fun i => (a.toMap i).subset
  have hg := a.isBundleChain.generic
  have hU : (a.slide (SSet.stdSimplex.const 1 1 (op ⦋p⦌))).U = fun _ => a.U 0 := by
    funext i
    refine Set.ext fun y => ?_
    change (y.1, y.2, clock _ y.2.1) ∈ _ ∧ (a.iso i 0 (y.1, y.2, clock _ y.2.1), y.2) ∈ a.U 0 ↔ _
    rw [clock_const_one]
    refine ⟨fun h => ?_, fun h =>
      ⟨⟨hD 0 h, ⟨zero_le_one, le_rfl⟩, fun h => absurd h one_ne_zero⟩, ?_⟩⟩
    · rw [(hg i 0 y h.1.1).1] at h
      exact h.2
    · rw [(hg i 0 y (hD 0 h)).1]
      exact h
  refine ext_of_mem rfl hU (fun i x hx => ?_) fun i j x hx => ?_
  · have h := a.slide_of_mem _ hx
    have h' := hg i 0 x (hD 0 ((congrFun hU i).le hx))
    simp only [clock_const_one, h'.1, h'.2, mul_one] at h
    exact h
  · have h := a.slide_iso_of_mem _ j hx
    have h' := hg i j (x.1, x.2.1) hx.1
    have hr := a.isBundleChain.refl 0 x ⟨hx.1, hx.2.1, fun h => (congrFun hU i).le (hx.2.2 h)⟩
    simp only [slidePoint, clock_const_one, sub_self, zero_mul, zero_add] at h
    exact ⟨(h.1.trans h'.1).trans hr.1.symm,
      h.2.trans (funext fun u => (h'.2 u).trans (hr.2 u).symm)⟩

end BundleSimplex

/-- **The nerve of the groupoid of bundles does not depend on the degree**, up to weak
equivalence. -/
theorem isWeakEquivalence_bundleNerve_map (n : ℕ) :
    HigherCat.IsWeakEquivalence
      ((bundleNerve R K E).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) := by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _
    ((bundleNerve R K E).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) ?_ ?_
  · refine (HigherCat.HomotopyClass.mk_eq_of_homotopy (HigherCat.homotopyOfEnds {
      app L := TypeCat.ofHom fun z => BundleSimplex.slide z.1 z.2
      naturality L L' f := ?_ } ?_ ?_)).symm
    · ext z : 3
      exact BundleSimplex.slide_restrict z.1 z.2 f.unop.toOrderHom
    · ext L a : 5
      exact BundleSimplex.slide_zero a
    · ext L a : 5
      exact BundleSimplex.slide_one a
  · rw [← Functor.map_comp, ← op_comp, SimplexCategory.isTerminalZero.hom_ext (_ ≫ _) (𝟙 _),
      op_id, CategoryTheory.Functor.map_id]

end HigherFusion.Region

end
