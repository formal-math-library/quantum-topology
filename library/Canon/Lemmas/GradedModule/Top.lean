import Canon.Lemmas.GradedModule.Linear
import Canon.Lemmas.GradedModule.SimpleQuotient
import Canon.Lemmas.KTheory.GradedSum
import Mathlib.RingTheory.LocalRing.Defs

/-!
# Tops of graded projective modules with local endomorphism ring

Let `P` be a finitely generated projective graded module whose ring of degree-preserving
endomorphisms is local.

* `GradedModuleCatB.eq_top_or_eq_top_of_sup_eq_top`: two homogeneous submodules of `P` whose sum
  is `P` cannot both be proper.
* `GradedModuleCatB.radical`: the intersection of the maximal homogeneous submodules of a graded
  module; for `P` it is the largest proper homogeneous submodule (`radical_ne_top`, `le_radical`).
* `GradedModuleCatB.top`, `GradedModuleCatB.topπ`: the quotient by the radical and the quotient
  map; the top of `P` is graded simple (`isSimple_top`).
* `GradedModuleCatB.topDesc`: every morphism from a graded module to a graded simple module factors
  through the top.
* `GradedModuleCatB.ker_eq_radical_of_ne_zero`: the kernel of a nonzero morphism from `P` to a
  graded simple module `L` is the radical, so that `L` is the top of `P` (`topIsoOfNeZero`).
* `GradedModuleCatB.nonempty_iso_of_top`, `nonempty_iso_of_hom_ne_zero`,
  `nonempty_iso_iff_nonempty_top_iso`: the top determines `P`, and is determined by it.
* `GradedModuleCatB.exists_smul_eq_of_isSplit`: over a split graded algebra the morphisms from
  `P` to a graded simple module are the scalar multiples of one of them.
-/

universe u v w

open CategoryTheory DirectSum

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

section Local

variable {P : GradedModuleCatB 𝒜}

/-- In a finitely generated projective graded module with local endomorphism ring, two
homogeneous submodules whose sum is the whole module cannot both be proper. -/
theorem eq_top_or_eq_top_of_sup_eq_top (hP : isFGProjective 𝒜 P) [IsLocalRing (End P)]
    {N₁ N₂ : Submodule A P} (h₁ : P.IsHomogeneous N₁) (h₂ : P.IsHomogeneous N₂)
    (h : N₁ ⊔ N₂ = ⊤) : N₁ = ⊤ ∨ N₂ = ⊤ := by
  let s : (subObj N₁ h₁).prod (subObj N₂ h₂) ⟶ P :=
    (prodBicone _ _).fst ≫ subObjι N₁ h₁ + (prodBicone _ _).snd ≫ subObjι N₂ h₂
  have hs : Function.Surjective s.1 := by
    intro x
    obtain ⟨y, hy, z, hz, rfl⟩ :=
      Submodule.mem_sup.1 (h ▸ Submodule.mem_top : x ∈ N₁ ⊔ N₂)
    exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩
  obtain ⟨l, hl⟩ := exists_lift_of_isFGProjective hP s (𝟙 P) hs
  let a₁ : End P := l ≫ (prodBicone _ _).fst ≫ subObjι N₁ h₁
  let a₂ : End P := l ≫ (prodBicone _ _).snd ≫ subObjι N₂ h₂
  have hsum : a₁ + a₂ = 1 :=
    (Preadditive.comp_add _ _ _ l _ _).symm.trans hl
  have key : ∀ (a : End P) (N : Submodule A P), (∀ x, a.1 x ∈ N) → IsUnit a →
      N = ⊤ := by
    intro a N ha hu
    obtain ⟨b, hb, -⟩ := isUnit_iff_exists.1 hu
    refine eq_top_iff.2 fun x _ => ?_
    have hx : a.1 (b.1 x) = x := congrArg (fun g : P ⟶ P => g.1 x) hb
    rw [← hx]
    exact ha _
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hu | hu
  · exact Or.inl (key a₁ N₁ (fun x => Subtype.property
      (show N₁ from (l ≫ (prodBicone (subObj N₁ h₁) (subObj N₂ h₂)).fst).1 x)) hu)
  · exact Or.inr (key a₂ N₂ (fun x => Subtype.property
      (show N₂ from (l ≫ (prodBicone (subObj N₁ h₁) (subObj N₂ h₂)).snd).1 x)) hu)

/-- The radical of a graded module: the intersection of its maximal homogeneous submodules, the
whole module if it has none. -/
def radical (M : GradedModuleCatB 𝒜) : Submodule A M :=
  sInf {N | Maximal (fun N => M.IsHomogeneous N ∧ N ≠ ⊤) N}

/-- The radical is a homogeneous submodule. -/
theorem isHomogeneous_radical (M : GradedModuleCatB 𝒜) : M.IsHomogeneous M.radical := by
  rw [isHomogeneous_iff_component_mem]
  intro n x hx
  rw [radical, Submodule.mem_sInf] at hx ⊢
  exact fun N hN => (isHomogeneous_iff_component_mem _).1 hN.1.1 n x (hx N hN)

/-- In a finitely generated projective graded module with local endomorphism ring the radical
contains every proper homogeneous submodule. -/
theorem le_radical (hP : isFGProjective 𝒜 P) [IsLocalRing (End P)] {N : Submodule A P}
    (hN : P.IsHomogeneous N) (h : N ≠ ⊤) : N ≤ P.radical := by
  refine le_sInf fun N' hN' => le_sup_left.trans (hN'.2 ⟨hN.sup hN'.1.1, fun ht => ?_⟩ le_sup_right)
  exact (eq_top_or_eq_top_of_sup_eq_top hP hN hN'.1.1 ht).elim h hN'.1.2

/-- A graded module whose endomorphism ring is not the zero ring has a nonzero element. -/
theorem exists_ne_zero_of_nontrivial_end [Nontrivial (End P)] : ∃ x : P, x ≠ 0 := by
  by_contra h
  have h0 : ∀ x : P, x = 0 := fun x => by_contra fun hx => h ⟨x, hx⟩
  exact one_ne_zero (α := End P) (hom_ext_apply fun x => by rw [h0 x, map_zero, map_zero])

/-- The radical of a finitely generated projective graded module with local endomorphism ring
is a proper submodule: it is the largest proper homogeneous submodule. -/
theorem radical_ne_top (hP : isFGProjective 𝒜 P) [IsLocalRing (End P)] : P.radical ≠ ⊤ := by
  let S : Set (Submodule A P) := {N | P.IsHomogeneous N ∧ N ≠ ⊤}
  have hS : sSup S ≠ ⊤ := by
    intro htop
    have hc : IsCompactElement (⊤ : Submodule A P) :=
      (Submodule.fg_iff_compact ⊤).1 hP.1.fg_top
    have hne : S.Nonempty := by
      obtain ⟨x, hx⟩ := exists_ne_zero_of_nontrivial_end (P := P)
      refine ⟨⊥, isHomogeneous_bot, fun h => hx ?_⟩
      exact (Submodule.mem_bot A).1 (h ▸ Submodule.mem_top)
    have hdir : DirectedOn (· ≤ ·) S := by
      intro N₁ h₁ N₂ h₂
      refine ⟨N₁ ⊔ N₂, ⟨h₁.1.sup h₂.1, fun h => ?_⟩, le_sup_left, le_sup_right⟩
      rcases eq_top_or_eq_top_of_sup_eq_top hP h₁.1 h₂.1 h with h | h
      exacts [h₁.2 h, h₂.2 h]
    obtain ⟨N, hN, hle⟩ := (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le _ _).1 hc
      _ hne hdir htop.ge
    exact hN.2 (top_le_iff.1 hle)
  have hmax : Maximal (fun N => P.IsHomogeneous N ∧ N ≠ ⊤) (sSup S) :=
    ⟨⟨isHomogeneous_sSup fun _ hN => hN.1, hS⟩, fun _ hN _ => le_sSup hN⟩
  exact fun h => hS (top_le_iff.1 (h ▸ sInf_le hmax))

end Local

section Top

variable {M P Q L : GradedModuleCatB 𝒜}

/-- The top of a graded module: its quotient by the radical. -/
noncomputable def top (M : GradedModuleCatB 𝒜) : GradedModuleCatB 𝒜 :=
  quotObj M.radical M.isHomogeneous_radical

/-- The quotient map of a graded module onto its top. -/
noncomputable def topπ (M : GradedModuleCatB 𝒜) : M ⟶ M.top :=
  quotObjπ M.radical M.isHomogeneous_radical

/-- The quotient map onto the top is surjective. -/
theorem topπ_surjective (M : GradedModuleCatB 𝒜) : Function.Surjective (topπ M).1 :=
  quotObjπ_surjective _ _

/-- The kernel of the quotient map onto the top is the radical. -/
theorem ker_topπ (M : GradedModuleCatB 𝒜) : LinearMap.ker (topπ M).1 = M.radical :=
  ker_quotObjπ _ _

/-- The top of a finitely generated projective graded module with local endomorphism ring is
graded simple. -/
theorem isSimple_top (hP : isFGProjective 𝒜 P) [IsLocalRing (End P)] : P.top.IsSimple := by
  refine ⟨?_, fun N hN => ?_⟩
  · obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 (radical_ne_top hP))
    refine ⟨(topπ P).1 x, fun h => hx ?_⟩
    rw [← ker_topπ]
    exact LinearMap.mem_ker.2 h
  · rw [← Submodule.map_comap_eq_of_surjective (topπ_surjective P) N]
    by_cases h : N.comap (topπ P).1 = ⊤
    · right
      rw [h, Submodule.map_top, LinearMap.range_eq_top.2 (topπ_surjective P)]
    · left
      have hle := le_radical hP (hN.comap (topπ P)) h
      rw [← ker_topπ] at hle
      rw [eq_bot_iff]
      refine (Submodule.map_mono hle).trans ?_
      rw [Submodule.map_le_iff_le_comap, Submodule.comap_bot]

/-- The kernel of a nonzero morphism to a graded simple module is a maximal homogeneous
submodule. -/
theorem maximal_ker (hL : L.IsSimple) (f : M ⟶ L) (hf : f ≠ 0) :
    Maximal (fun N => M.IsHomogeneous N ∧ N ≠ ⊤) (LinearMap.ker f.1) := by
  refine ⟨⟨?_, fun h => hf (hom_ext (LinearMap.ker_eq_top.1 h))⟩, fun N hN hle => ?_⟩
  · rw [← Submodule.comap_bot]
    exact isHomogeneous_bot.comap f
  · rcases hL.2 _ (hN.1.map f) with h | h
    · exact LinearMap.le_ker_iff_map.2 h
    · refine absurd (eq_top_iff.2 fun x _ => ?_) hN.2
      obtain ⟨y, hy, hyx⟩ : f.1 x ∈ N.map f.1 := h ▸ Submodule.mem_top
      have hxy : x - y ∈ N := hle (by rw [LinearMap.mem_ker, map_sub, hyx, sub_self])
      simpa using add_mem hxy hy

/-- Every morphism from a graded module to a graded simple module vanishes on the radical. -/
theorem radical_le_ker (hL : L.IsSimple) (f : M ⟶ L) : M.radical ≤ LinearMap.ker f.1 := by
  by_cases hf : f = 0
  · subst hf
    rw [zero_val, LinearMap.ker_zero]
    exact le_top
  · exact sInf_le (maximal_ker hL f hf)

/-- The kernel of a nonzero morphism from a finitely generated projective graded module with
local endomorphism ring to a graded simple module is the radical. -/
theorem ker_eq_radical_of_ne_zero (hP : isFGProjective 𝒜 P) [IsLocalRing (End P)]
    (hL : L.IsSimple) (f : P ⟶ L) (hf : f ≠ 0) : LinearMap.ker f.1 = P.radical :=
  le_antisymm (le_radical hP (maximal_ker hL f hf).1.1 (maximal_ker hL f hf).1.2)
    (radical_le_ker hL f)

/-- The morphism from the top induced by a morphism to a graded simple module. -/
noncomputable def topDesc (hL : L.IsSimple) (f : M ⟶ L) : M.top ⟶ L :=
  quotObjDesc _ _ f (radical_le_ker hL f)

/-- The induced morphism from the top composed with the quotient map is the morphism. -/
theorem topπ_topDesc (hL : L.IsSimple) (f : M ⟶ L) : topπ M ≫ topDesc hL f = f :=
  quotObjπ_desc _ _ _ _

/-- A nonzero morphism from a finitely generated projective graded module with local
endomorphism ring to a graded simple module identifies the top of the module with the simple
module. -/
noncomputable def topIsoOfNeZero (hP : isFGProjective 𝒜 P) [IsLocalRing (End P)]
    (hL : L.IsSimple) (f : P ⟶ L) (hf : f ≠ 0) : P.top ≅ L :=
  isoOfBijective (topDesc hL f) ⟨by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ (ker_eq_radical_of_ne_zero hP hL f hf).le,
    fun y => by
      obtain ⟨x, rfl⟩ := hL.surjective_of_ne_zero f hf y
      exact ⟨(topπ P).1 x, rfl⟩⟩

/-- The identification of the top with the simple module is compatible with the quotient
map. -/
theorem topπ_topIsoOfNeZero_hom (hP : isFGProjective 𝒜 P) [IsLocalRing (End P)]
    (hL : L.IsSimple) (f : P ⟶ L) (hf : f ≠ 0) :
    topπ P ≫ (topIsoOfNeZero hP hL f hf).hom = f :=
  topπ_topDesc hL f

/-- An endomorphism of a finitely generated projective graded module with local endomorphism
ring that induces the identity on the top is invertible. -/
theorem isUnit_of_comp_topπ (hP : isFGProjective 𝒜 P) [IsLocalRing (End P)] (a : End P)
    (ha : a ≫ topπ P = topπ P) : IsUnit a := by
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel a (1 : End P)) with hu | hu
  · exact hu
  · obtain ⟨b, hb, -⟩ := isUnit_iff_exists.1 hu
    refine (radical_ne_top hP (eq_top_iff.2 fun x _ => ?_)).elim
    have hx : (1 - a : End P).1 (b.1 x) = x := congrArg (fun g : P ⟶ P => g.1 x) hb
    rw [← hx, ← ker_topπ, LinearMap.mem_ker]
    have h1 : (1 - a : End P) ≫ topπ P = 0 := by
      rw [Preadditive.sub_comp, ha]
      exact sub_eq_zero.2 (Category.id_comp _)
    exact congrArg (fun g : P ⟶ P.top => g.1 (b.1 x)) h1

/-- Two finitely generated projective graded modules with local endomorphism rings are
isomorphic exactly when their tops are isomorphic. -/
theorem nonempty_iso_iff_nonempty_top_iso (hP : isFGProjective 𝒜 P) (hQ : isFGProjective 𝒜 Q)
    [IsLocalRing (End P)] [IsLocalRing (End Q)] :
    Nonempty (P ≅ Q) ↔ Nonempty (P.top ≅ Q.top) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨topIsoOfNeZero hP (isSimple_top hQ) (e.hom ≫ topπ Q) fun h => ?_⟩
    obtain ⟨y, hy⟩ := (isSimple_top hQ).1
    obtain ⟨x, rfl⟩ := topπ_surjective Q y
    refine hy ?_
    have h1 : (e.inv ≫ e.hom ≫ topπ Q).1 x = 0 := by
      rw [h, Limits.comp_zero]
      rfl
    rwa [Iso.inv_hom_id_assoc] at h1
  · rintro ⟨φ⟩
    obtain ⟨f, hf⟩ := exists_lift_of_isFGProjective hP (topπ Q) (topπ P ≫ φ.hom)
      (topπ_surjective Q)
    obtain ⟨g, hg⟩ := exists_lift_of_isFGProjective hQ (topπ P) (topπ Q ≫ φ.inv)
      (topπ_surjective P)
    have hfg : IsUnit (show End P from f ≫ g) := isUnit_of_comp_topπ hP _ (by
      rw [Category.assoc, hg, reassoc_of% hf, Iso.hom_inv_id, Category.comp_id])
    have hgf : IsUnit (show End Q from g ≫ f) := isUnit_of_comp_topπ hQ _ (by
      rw [Category.assoc, hf, reassoc_of% hg, Iso.inv_hom_id, Category.comp_id])
    have hfg' : IsIso (f ≫ g) := (isUnit_iff_isIso _).1 hfg
    have hgf' : IsIso (g ≫ f) := (isUnit_iff_isIso _).1 hgf
    have h1 : f ≫ g ≫ inv (f ≫ g) = 𝟙 P := by rw [← Category.assoc, IsIso.hom_inv_id]
    have h2 : (inv (g ≫ f) ≫ g) ≫ f = 𝟙 Q := by rw [Category.assoc, IsIso.inv_hom_id]
    have h3 : inv (g ≫ f) ≫ g = g ≫ inv (f ≫ g) := by
      calc inv (g ≫ f) ≫ g = (inv (g ≫ f) ≫ g) ≫ f ≫ g ≫ inv (f ≫ g) := by
            rw [h1, Category.comp_id]
        _ = ((inv (g ≫ f) ≫ g) ≫ f) ≫ g ≫ inv (f ≫ g) := (Category.assoc _ _ _).symm
        _ = g ≫ inv (f ≫ g) := by rw [h2, Category.id_comp]
    exact ⟨⟨f, g ≫ inv (f ≫ g), h1, by rw [← h3, h2]⟩⟩

/-- The top is unique: two graded simple quotients of `P` are isomorphic. -/
theorem nonempty_iso_of_top {P L L' : GradedModuleCatB 𝒜} (hP : isFGProjective 𝒜 P)
    (hloc : IsLocalRing (End P)) (hL : L.IsSimple) (hL' : L'.IsSimple) (π : P ⟶ L)
    (hπ : π ≠ 0) (g : P ⟶ L') (hg : g ≠ 0) : Nonempty (L ≅ L') :=
  ⟨(topIsoOfNeZero hP hL π hπ).symm ≪≫ topIsoOfNeZero hP hL' g hg⟩

/-- Two finitely generated projectives with local endomorphism rings that map nontrivially to
the same graded simple module are isomorphic. -/
theorem nonempty_iso_of_hom_ne_zero {P Q L : GradedModuleCatB 𝒜} (hP : isFGProjective 𝒜 P)
    (hQ : isFGProjective 𝒜 Q) (hlocP : IsLocalRing (End P)) (hlocQ : IsLocalRing (End Q))
    (hL : L.IsSimple) (π : P ⟶ L) (g : Q ⟶ L) (hπ : π ≠ 0) (hg : g ≠ 0) :
    Nonempty (P ≅ Q) :=
  (nonempty_iso_iff_nonempty_top_iso hP hQ).2
    ⟨topIsoOfNeZero hP hL π hπ ≪≫ (topIsoOfNeZero hQ hL g hg).symm⟩

end Top

section Split

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- Over a split algebra the top map is unique up to a scalar. -/
theorem exists_smul_eq_of_isSplit (hsplit : IsSplit k 𝒜) {P L : GradedModuleCatB 𝒜}
    (hP : isFGProjective 𝒜 P) (hloc : IsLocalRing (End P)) (hL : L.IsSimple) (π π' : P ⟶ L)
    (hπ : π ≠ 0) : ∃ c : k, π' = c • π := by
  obtain ⟨c, hc⟩ := hsplit L hL ((topIsoOfNeZero hP hL π hπ).inv ≫ topDesc hL π')
  refine ⟨c, hom_ext_apply fun x => ?_⟩
  have h1 : π ≫ (topIsoOfNeZero hP hL π hπ).inv ≫ topDesc hL π' = π' :=
    calc π ≫ (topIsoOfNeZero hP hL π hπ).inv ≫ topDesc hL π'
        = (topπ P ≫ (topIsoOfNeZero hP hL π hπ).hom) ≫
            (topIsoOfNeZero hP hL π hπ).inv ≫ topDesc hL π' := by
          rw [topπ_topIsoOfNeZero_hom]
      _ = topπ P ≫ topDesc hL π' := by rw [Category.assoc, Iso.hom_inv_id_assoc]
      _ = π' := topπ_topDesc hL π'
  rw [smul_val_apply, ← hc]
  exact (congrArg (fun t : P ⟶ L => t.1 x) h1).symm

end Split

end GradedModuleCatB
