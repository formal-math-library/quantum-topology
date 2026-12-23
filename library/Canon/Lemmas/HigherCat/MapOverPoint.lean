import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.HoPullbackOfIso

/-!
# Points of homotopy fibre products of mapping spaces

The mapping space `Map(M, X)` of simplicial sets is the internal hom. Its points are the maps
`M ⟶ X`, its paths are the simplicial homotopies, and the points of a homotopy fibre product
are the triples of two points and a path between their images. These descriptions are
assembled for homotopy fibre products of cospans of mapping spaces.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {M N X : SSet.{u}}

/-- The projection `M ⊗ Δ[0] ⟶ M` followed by its section is the identity. -/
theorem fst_comp_lift_id_from (M : SSet.{u}) :
    fst M Δ[0] ≫ lift (𝟙 M) (SSet.stdSimplex.isTerminalObj₀.from M) = 𝟙 (M ⊗ Δ[0]) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Two maps `M ⟶ X` that give the same point of the mapping space are equal. -/
theorem curry_fst_comp_injective :
    Function.Injective fun φ : M ⟶ X => MonoidalClosed.curry (fst M Δ[0] ≫ φ) := by
  intro φ φ' h
  have h' : fst M Δ[0] ≫ φ = fst M Δ[0] ≫ φ' := MonoidalClosed.curry_injective h
  have := congrArg (fun k => lift (𝟙 M) (SSet.stdSimplex.isTerminalObj₀.from M) ≫ k) h'
  simpa using this

/-- Every point of the mapping space `Map(M, X)` is given by a map `M ⟶ X`. -/
theorem exists_curry_fst_comp_eq (a : Δ[0] ⟶ (ihom M).obj X) :
    ∃ φ : M ⟶ X, MonoidalClosed.curry (fst M Δ[0] ≫ φ) = a :=
  ⟨lift (𝟙 M) (SSet.stdSimplex.isTerminalObj₀.from M) ≫ MonoidalClosed.uncurry a, by
    rw [reassoc_of% fst_comp_lift_id_from M, MonoidalClosed.curry_uncurry]⟩

/-- Post-composition with `ψ` sends the point `f` of `Map(M, N)` to the point `f ≫ ψ`. -/
theorem curry_fst_comp_ihom_map (f : M ⟶ N) (ψ : N ⟶ X) :
    MonoidalClosed.curry (fst M Δ[0] ≫ f) ≫ (ihom M).map ψ =
      MonoidalClosed.curry (fst M Δ[0] ≫ f ≫ ψ) := by
  rw [← MonoidalClosed.curry_natural_right, Category.assoc]

/-- The end `i` of the path of `Map(M, X)` given by a map `h` on the cylinder `M ⊗ Δ[1]` is the
point given by the restriction of `h` to the end `i` of the cylinder. -/
theorem intervalVertex_comp_curry (i : Fin 2) (h : M ⊗ Δ[1] ⟶ X) :
    intervalVertex i ≫ MonoidalClosed.curry h = MonoidalClosed.curry
      (fst M Δ[0] ≫ lift (𝟙 M) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ h) := by
  rw [← MonoidalClosed.curry_natural_left, ← Category.assoc]
  rfl

/-- A path in the mapping space `Map(M, X)` between the points given by two maps is a
simplicial homotopy between the maps. -/
theorem exists_path_curry_iff_nonempty_homotopy (α β : M ⟶ X) :
    (∃ γ : Δ[1] ⟶ (ihom M).obj X,
      intervalVertex 0 ≫ γ = MonoidalClosed.curry (fst M Δ[0] ≫ α) ∧
        intervalVertex 1 ≫ γ = MonoidalClosed.curry (fst M Δ[0] ≫ β)) ↔
      Nonempty (SSet.Homotopy α β) := by
  constructor
  · rintro ⟨γ, h₀, h₁⟩
    obtain ⟨h, rfl⟩ : ∃ h, MonoidalClosed.curry h = γ :=
      ⟨MonoidalClosed.uncurry γ, MonoidalClosed.curry_uncurry γ⟩
    rw [intervalVertex_comp_curry] at h₀ h₁
    exact ⟨homotopyOfEnds h (curry_fst_comp_injective h₀) (curry_fst_comp_injective h₁)⟩
  · rintro ⟨H⟩
    refine ⟨MonoidalClosed.curry H.h, ?_, ?_⟩
    · rw [intervalVertex_comp_curry]
      exact congrArg (fun k => MonoidalClosed.curry (fst M Δ[0] ≫ k)) H.h₀
    · rw [intervalVertex_comp_curry]
      exact congrArg (fun k => MonoidalClosed.curry (fst M Δ[0] ≫ k)) H.h₁

/-- The points of a homotopy fibre product are the triples of a point of each of the two
spaces and a path between their images. -/
theorem nonempty_point_hoPullback_iff {A B Z : SSet.{u}} (f : A ⟶ Z) (g : B ⟶ Z) :
    Nonempty (Δ[0] ⟶ hoPullback f g) ↔ ∃ (a : Δ[0] ⟶ A) (b : Δ[0] ⟶ B) (γ : Δ[1] ⟶ Z),
      intervalVertex 0 ≫ γ = a ≫ f ∧ intervalVertex 1 ≫ γ = b ≫ g := by
  constructor
  · rintro ⟨p⟩
    obtain ⟨γ, hγ⟩ := pathSpace.exists_ofHom_eq (p ≫ hoPullback.path f g)
    refine ⟨p ≫ hoPullback.fst f g, p ≫ hoPullback.snd f g, γ, ?_, ?_⟩
    · rw [Category.assoc, hoPullback.condition₀, ← Category.assoc, ← hγ, pathSpace.ofHom_ev]
    · rw [Category.assoc, hoPullback.condition₁, ← Category.assoc, ← hγ, pathSpace.ofHom_ev]
  · rintro ⟨a, b, γ, h₀, h₁⟩
    exact ⟨hoPullback.mk a b (pathSpace.ofHom γ) (by rw [pathSpace.ofHom_ev, h₀])
      (by rw [pathSpace.ofHom_ev, h₁])⟩

/-- The homotopy fibre of post-composition with `ψ` over the point `φ` of `Map(M, X)` has a
point exactly when some map `f : M ⟶ N` has `f ≫ ψ` homotopic to `φ`. -/
theorem nonempty_point_hoPullback_ihom_map_iff (φ : M ⟶ X) (ψ : N ⟶ X) :
    Nonempty (Δ[0] ⟶
      hoPullback ((ihom M).map ψ) (MonoidalClosed.curry (fst M Δ[0] ≫ φ))) ↔
      ∃ f : M ⟶ N, Nonempty (SSet.Homotopy (f ≫ ψ) φ) := by
  rw [nonempty_point_hoPullback_iff]
  constructor
  · rintro ⟨a, b, γ, h₀, h₁⟩
    obtain ⟨f, rfl⟩ := exists_curry_fst_comp_eq a
    obtain rfl : b = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [curry_fst_comp_ihom_map] at h₀
    rw [Category.id_comp] at h₁
    exact ⟨f, (exists_path_curry_iff_nonempty_homotopy _ _).1 ⟨γ, h₀, h₁⟩⟩
  · rintro ⟨f, hf⟩
    obtain ⟨γ, h₀, h₁⟩ := (exists_path_curry_iff_nonempty_homotopy _ _).2 hf
    exact ⟨MonoidalClosed.curry (fst M Δ[0] ≫ f), 𝟙 _, γ,
      by rw [curry_fst_comp_ihom_map]; exact h₀, by rw [Category.id_comp]; exact h₁⟩

/-- The homotopy fibre product of the point `φ` of `Map(M, X)` and of post-composition with
`ψ`, in this order, has a point exactly when some map `f : M ⟶ N` has `φ` homotopic to
`f ≫ ψ`. -/
theorem nonempty_point_hoPullback_curry_ihom_map_iff (φ : M ⟶ X) (ψ : N ⟶ X) :
    Nonempty (Δ[0] ⟶
      hoPullback (MonoidalClosed.curry (fst M Δ[0] ≫ φ)) ((ihom M).map ψ)) ↔
      ∃ f : M ⟶ N, Nonempty (SSet.Homotopy φ (f ≫ ψ)) := by
  rw [nonempty_point_hoPullback_iff]
  constructor
  · rintro ⟨a, b, γ, h₀, h₁⟩
    obtain ⟨f, rfl⟩ := exists_curry_fst_comp_eq b
    obtain rfl : a = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [curry_fst_comp_ihom_map] at h₁
    rw [Category.id_comp] at h₀
    exact ⟨f, (exists_path_curry_iff_nonempty_homotopy _ _).1 ⟨γ, h₀, h₁⟩⟩
  · rintro ⟨f, hf⟩
    obtain ⟨γ, h₀, h₁⟩ := (exists_path_curry_iff_nonempty_homotopy _ _).2 hf
    exact ⟨𝟙 _, MonoidalClosed.curry (fst M Δ[0] ≫ f), γ,
      by rw [Category.id_comp]; exact h₀, by rw [curry_fst_comp_ihom_map]; exact h₁⟩

/-- A path of a simplicial set is determined by its map from the interval. -/
theorem pathSpace.ofHom_injective {Z : SSet.{u}} :
    Function.Injective (pathSpace.ofHom : (Δ[1] ⟶ Z) → (Δ[0] ⟶ pathSpace Z)) := by
  intro γ γ' h
  have h' : fst Δ[1] Δ[0] ≫ γ = fst Δ[1] Δ[0] ≫ γ' := MonoidalClosed.curry_injective h
  have := congrArg (fun k => lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) ≫ k) h'
  simpa using this

/-- Two points of a simplicial set are the ends of a simplicial homotopy between the maps from
the point exactly when an edge joins them. -/
theorem nonempty_homotopy_const_iff_nonempty_edge (x y : X _⦋0⦌) :
    Nonempty (SSet.Homotopy (SSet.const x : Δ[0] ⟶ X) (SSet.const y)) ↔
      Nonempty (SSet.Edge x y) := by
  rw [← pathSpace.exists_hom_iff_nonempty_edge]
  constructor
  · rintro ⟨H⟩
    refine ⟨pathSpace.ofHom (lift (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) ≫ H.h),
      ?_, ?_⟩
    · have e : intervalVertex 0 ≫ lift (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) =
          (SSet.ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) :=
        CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by simp [SSet.ι₀]; rfl)
      rw [pathSpace.ofHom_ev, ← Category.assoc, e]
      exact H.h₀
    · have e : intervalVertex 1 ≫ lift (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) =
          (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) :=
        CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by simp [SSet.ι₁]; rfl)
      rw [pathSpace.ofHom_ev, ← Category.assoc, e]
      exact H.h₁
  · rintro ⟨p, h₀, h₁⟩
    obtain ⟨γ, rfl⟩ := pathSpace.exists_ofHom_eq p
    rw [pathSpace.ofHom_ev] at h₀ h₁
    refine ⟨homotopyOfEnds (snd Δ[0] Δ[1] ≫ γ) ?_ ?_⟩
    · rw [← h₀, ← Category.assoc]; rfl
    · rw [← h₁, ← Category.assoc]; rfl

/-- The mapping space into a terminal simplicial set is terminal, so each of its points is an
isomorphism from the point. -/
theorem isIso_curry_fst_comp_of_isTerminal {T : SSet.{u}} (hT : Limits.IsTerminal T)
    (φ : M ⟶ T) : IsIso (MonoidalClosed.curry (fst M Δ[0] ≫ φ)) := by
  have hT' : Limits.IsTerminal ((ihom M).obj T) :=
    Limits.IsTerminal.ofUniqueHom (fun Z => MonoidalClosed.curry (hT.from _))
      fun Z m => MonoidalClosed.uncurry_injective (hT.hom_ext _ _)
  exact ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
    hT'.hom_ext _ _⟩

/-- The map from a simplicial set `N` to the mapping space `Map(Δ[0], N)` by constant maps is
an isomorphism. -/
theorem isIso_curry_snd_stdSimplex_zero (N : SSet.{u}) : IsIso (MonoidalClosed.curry (snd Δ[0] N)) := by
  have hs : ∀ Y : SSet.{u},
      snd Δ[0] Y ≫ lift (SSet.stdSimplex.isTerminalObj₀.from Y) (𝟙 Y) = 𝟙 (Δ[0] ⊗ Y) := fun Y =>
    CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  refine ⟨lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (ihom.ev Δ[0]).app N, ?_, ?_⟩
  · have h1 : MonoidalClosed.curry (snd Δ[0] N) ≫
        lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 ((ihom Δ[0]).obj N)) =
        lift (SSet.stdSimplex.isTerminalObj₀.from N) (𝟙 N) ≫
          (Δ[0] ◁ MonoidalClosed.curry (snd Δ[0] N)) :=
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by simp)
    rw [← Category.assoc, h1, Category.assoc, ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_curry, lift_snd]
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd,
      ← Category.assoc, hs, Category.id_comp, MonoidalClosed.uncurry_id_eq_ev]

/-- For maps out of the point, the homotopy fibre of post-composition with `ψ` over the point
given by a vertex `x` is isomorphic to the homotopy fibre of `ψ` over `x`. -/
theorem nonempty_iso_hoPullback_ihom_map_point (ψ : N ⟶ X) (x : X _⦋0⦌) :
    Nonempty (hoPullback ψ (SSet.const x : Δ[0] ⟶ X) ≅ hoPullback ((ihom Δ[0]).map ψ)
      (MonoidalClosed.curry (fst Δ[0] Δ[0] ≫ (SSet.const x : Δ[0] ⟶ X)))) := by
  have hf : ψ ≫ MonoidalClosed.curry (snd Δ[0] X) =
      MonoidalClosed.curry (snd Δ[0] N) ≫ (ihom Δ[0]).map ψ := by
    rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left,
      whiskerLeft_snd]
  have hg : (SSet.const x : Δ[0] ⟶ X) ≫ MonoidalClosed.curry (snd Δ[0] X) =
      𝟙 Δ[0] ≫ MonoidalClosed.curry (fst Δ[0] Δ[0] ≫ (SSet.const x : Δ[0] ⟶ X)) := by
    rw [Category.id_comp, ← MonoidalClosed.curry_natural_left, whiskerLeft_snd]
    congr 2
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have := isIso_curry_snd_stdSimplex_zero N
  have := isIso_curry_snd_stdSimplex_zero X
  have := hoPullback.isIso_map (MonoidalClosed.curry (snd Δ[0] N)) (𝟙 Δ[0])
    (MonoidalClosed.curry (snd Δ[0] X)) hf hg
  exact ⟨asIso (hoPullback.map (MonoidalClosed.curry (snd Δ[0] N)) (𝟙 Δ[0])
    (MonoidalClosed.curry (snd Δ[0] X)) hf hg)⟩

/-- No map from the point to itself carries the end `0` of the interval to the end `1`. -/
theorem comp_intervalVertex_zero_ne (f : (Δ[0] : SSet.{u}) ⟶ Δ[0]) :
    f ≫ intervalVertex 0 ≠ (intervalVertex 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  intro h
  have h' := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ Δ[1] =>
    k.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) 0) h
  simp [intervalVertex, SSet.stdSimplex.isTerminalObj₀.hom_ext f (𝟙 _)] at h'
  exact absurd h' (by decide)

end HigherCat
