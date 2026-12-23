/-
Masks of rows of the steps of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode

/-!
# Masks of rows of the scan

For each step of the scan, the mask of the generators with a smoothing that hold a kept slot or
the target of a pivot.  The equations of a step are checked at these rows only; that a mask holds
all of them is checked with `KhovanovB.ColourScan.Step.keepOK`.

* `Knot.KnightMoveScan.step0Keep` to `Knot.KnightMoveScan.step37Keep`: the masks.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB.ColourScan

/-- The rows of step 0 that hold more than sources. -/
def step0Keep : ℕ :=
  joinNums
   [0x3]

/-- The rows of step 1 that hold more than sources. -/
def step1Keep : ℕ :=
  joinNums
   [0xf]

/-- The rows of step 2 that hold more than sources. -/
def step2Keep : ℕ :=
  joinNums
   [0xff]

/-- The rows of step 3 that hold more than sources. -/
def step3Keep : ℕ :=
  joinNums
   [0xffff]

/-- The rows of step 4 that hold more than sources. -/
def step4Keep : ℕ :=
  joinNums
   [0xffffefef]

/-- The rows of step 5 that hold more than sources. -/
def step5Keep : ℕ :=
  joinNums
   [0xfffff5dfffdf5]

/-- The rows of step 6 that hold more than sources. -/
def step6Keep : ℕ :=
  joinNums
   [0xffffffffaef7f9ff5]

/-- The rows of step 7 that hold more than sources. -/
def step7Keep : ℕ :=
  joinNums
   [0xfdffefbfbfbf77fffb9bd5]

/-- The rows of step 8 that hold more than sources. -/
def step8Keep : ℕ :=
  joinNums
   [0xffffffffababf7dff5ffff5]

/-- The rows of step 9 that hold more than sources. -/
def step9Keep : ℕ :=
  joinNums
   [0xeefebfffffdfff7575effbffdfd5]

/-- The rows of step 10 that hold more than sources. -/
def step10Keep : ℕ :=
  joinNums
   [0x3ffffffffffffffffffffffffffffff]

/-- The rows of step 11 that hold more than sources. -/
def step11Keep : ℕ :=
  joinNums
   [0xfffffffffffffffeffbefeffbefefbefbbffbbfeffffffefffbefbffbfbbb]

/-- The rows of step 12 that hold more than sources. -/
def step12Keep : ℕ :=
  joinNums
   [0xfeeeefefbfebfebfffefffffffbaffffffffffafffaebffbffafeffafbefaebffffbffffebfefffffaeb,
    0xfbefa]

/-- The rows of step 13 that hold more than sources. -/
def step13Keep : ℕ :=
  joinNums
   [0xffd7fd7ebfafff5aff7affbeff5afff5f5ff5fff9fd7afff5b7ff5f5afff5ff5ef7f9ebffd7edffff5f5,
    0xffbdffff5fff5fedfff5f5edebfd]

/-- The rows of step 14 that hold more than sources. -/
def step14Keep : ℕ :=
  joinNums
   [0xbbbafffeffffabfffffffffffffffabeefbfbefffffffffaefababeefaeeeeefffbeeebffffebbbbabab,
    0xbffffbbffbbefffffbbfffefeffaffbbb]

/-- The rows of step 15 that hold more than sources. -/
def step15Keep : ℕ :=
  joinNums
   [0xbfffffbbbbbbbbbffffeeeeeeeffabebfaffefafffffafffbffaafffbffffffaeaffffffffbfaebffeab,
    0xfeeeeeefffbfeeeefbfeffaffffafbebfafbeaebfebbfbfbfeb]

/-- The rows of step 16 that hold more than sources. -/
def step16Keep : ℕ :=
  joinNums
   [0xffeb7ffff7fad6b76b6f6b7777fffffffffffffbddfffeab7ffffffff7fffffffffffffffdfdbdbdfaad,
    0xfe7dffdf7675f6ddddddddfddb77ffeddf76adeddddfdffff75b6ddddddd]

/-- The rows of step 17 that hold more than sources. -/
def step17Keep : ℕ :=
  joinNums
   [0xefffd7d57575d57f7eeeeebbafeeabffeaf7d6ffffd7aeffbfeffeffdfbbbeabfbaabbeafbffffd75ff5,
    0xffdd7fffdd57fffffd5d7757fd57f7ffff77fd7ffffffffffffffffffd5fffddfeffd7bbfbbe]

/-- The rows of step 18 that hold more than sources. -/
def step18Keep : ℕ :=
  joinNums
   [0x6ff7f6aebff77dfd7f77b777b77f7deaaffffdbbf6eddfdff7b6ffffbfffdfbf6abfffbdbf77f7df7dfd,
    0xfde7f7fdedddde775ff5f775df7ddfdffddfdf7dffff5dff77bb7beddf77f7fddfff5d5f7ddfdf7f7df7]

/-- The rows of step 19 that hold more than sources. -/
def step19Keep : ℕ :=
  joinNums
   [0xff77ffffffffd55d557fdf77ff775f7fddf7757d55dd55d7ffd5dffffd77ff5fd7ddfffff555f55555d5,
    0xfffffeefffbf5fffff7ffffdfffffdfffeafffffffffffebbfabbffbabffefebefffdfffbff7fffd5d5f,
    0xbffffebe]

/-- The rows of step 20 that hold more than sources. -/
def step20Keep : ℕ :=
  joinNums
   [0x5d7f5d7775ffffefefffbebfdffffd7f7fffe5fefffdffbfefff7f7ffffdfffffbbefffffffffd75ffd5,
    0xf7df775577dd7ffefd75fdfd6bfefeffdffbfff77fdd577dbebd75fffffff57ffeffffffeffff57f5579,
    0xffff9d5ffffbf755effdffdf75ddd7d5d]

/-- The rows of step 21 that hold more than sources. -/
def step21Keep : ℕ :=
  joinNums
   [0xf7dfefeeeefbedfbeddee7f6f77fd7fd77bbbfffe7bffaff7fb59ff9ff7bfbbb9fafffdbf77ddf7df5fd,
    0xf7fbddffd7bff7fddf7fbf7fff7b7ff77f5f7fdf77bbfd7f7edeeeebfb9efbffed77dfb57b77ddd7f7b7,
    0xfffbfd75fdfffffdfbf777de5d7dd7ddf5f7fdfdf7fd7ffddf77dfb7fefd]

/-- The rows of step 22 that hold more than sources. -/
def step22Keep : ℕ :=
  joinNums
   [0xaaaf7df5557ffd5ff7ffdfd5dd55fffffb575b6ab5ffff6bfffffffffffffffd5d777f5555ffffff5755,
    0xfdfeaaaebfafff5f5fff5d7f57d7fffff7fffd7ff7fdf7ff7fffffffffffffffffefffeffffaebfddfff,
    0xb7fffffffffffffffdffffbbafdf5d75ddffffbff7fff7dfd5dfdd557557]

/-- The rows of step 23 that hold more than sources. -/
def step23Keep : ℕ :=
  joinNums
   [0x555ffffefefeeaffffebbefffffffdffffffffebffffdfffffdffff5f77d75575575f556efd57f555d55,
    0x77fffffffd5dffffffff77d577ff557fd755ddff77f6affeeeeaaffafdfff7ffdfddfffdf5faa9fddf7d,
    0xeabffffd7fdd777ffffbffffffdfffffffdffbfbfabffbfbffffbbffffffffefffffff7ffffdd5d57777,
    0xfdffffaeafebfe]

/-- The rows of step 24 that hold more than sources. -/
def step24Keep : ℕ :=
  joinNums
   [0xffffffffffefffffffffffffffffffffbfffffffeffffbeeefefeefbeffffffffffffbfffaffabffffaf,
    0xfaffafffffafaffffbefffeffffffffffffffffeffffffeeffbfffbffefbfefffffffeeefbbfffffffff,
    0xffbbfffeffeffbffffffffffffffffffffffffefffffffffffffffbbfffffffffffffffffefeffffffbf,
    0xfffffffffffffffffffffffffffffffffffffbfffeefaafffffffffff]

/-- The rows of step 25 that hold more than sources. -/
def step25Keep : ℕ :=
  joinNums
   [0xeffff7fff777efff7fffffffdfcfff77eefdfeebfcfccf373fffff7fffffdf7ff77fbfff6bfeafffbbaf,
    0xdefdf7dfd9faeffffeffffefff6ccfb3fffffffffdfffffbffff77fd7dfff6e9f77dbbbbbb7d5eeefeee,
    0xfef7fafdeeaf7fdffdaddaf7dde7efff7cfefffffffffff7fff7ffffb77ffffefffff77ffbdbbf7f9fff,
    0xfffefffffffbffffffffffbff977757576f7ffed777dd7fbbbffffddfff7fddffdf7fdffffefffffffdf,
    0x7775ddffffbfbbfdffbe9daab5bdddf6fffdffbfbfbddbaebdbddfefffdfbfffbdff76efdbbbbb77fbbd,
    0xfff7dfffffffffff77757bffbf7ffffffffffff5fdd7777777d77]

/-- The rows of step 26 that hold more than sources. -/
def step26Keep : ℕ :=
  joinNums
   [0xfebfe9f5ff5557ffa5ffff5fffff7dfebffebffffd577dadedf55ffffffebffff57ff55fbfffed5555e5,
    0x7efffbbd557ffffffffffffffff7af556f5ffb5fed7fff7babffee5fea77d7ddffffffffafffffffffeb,
    0x7d6aeafffffffeafffd7effb7ffbee7bff7d7fffffffbf7d75ffff7dfffdff5f5f7fffffffffff57fd55,
    0xffebfffffeaebbdffbd7eaff7ffffeefeeffffb7fdd5febfff5d7f5dffddfaf7fffeabfbffe7effd7ffd,
    0xafffffffebfffff75fffabfe5ffffff]

/-- The rows of step 27 that hold more than sources. -/
def step27Keep : ℕ :=
  joinNums
   [0xbfffaffafeefbbaeefeaffffbffffafffff7597973dffbaefaffff377ee8f3587ebfd42bcfd5b7ff57e5,
    0xeaaabffaef7f777fffebf592efebdfffadfee7eee7a7d555eeefffebffeedff7e9dfffe7fffaf5de336a,
    0xd742eff7bffdddfdffb423fdff7ebeebffefcffaefeeebffbebbafbaeaedfee6aaaaffffb7efeeaeefee,
    0x76d5d55bdaffffaff77f57fffbbbeb9effeefaaffebebd7bbaeeeeffaffaa05aeedda5efeaefeebf381a,
    0xbffbbfffeecefffeefbaaa8baffd43fffd7eabebaaeefbfffbbdfebaf5feffeef57d57ffdd96ee9dfffd,
    0xbfb]

/-- The rows of step 28 that hold more than sources. -/
def step28Keep : ℕ :=
  joinNums
   [0xfe5ddfff97775ffafaffbaffebeaeffee57fe5feef7bafe6e77df7effffeeee79efafaa9f7f7ff7fd7f5,
    0xffdf7ffeaef77f5ffaf7e77fdbd7faf6ffb77feff5dbbbfbdfbfdff9d7bbbaaddfeeeeeb5feedfefbffb,
    0xfffeefebffbfbbffffaeadffdebfd7dfbdd55beebfdffaabf]

/-- The rows of step 29 that hold more than sources. -/
def step29Keep : ℕ :=
  joinNums
   [0xefffffdf7fd7f777fd7f7dfebaeb7aeef76affa5f966abfb97dfffba77b77efffffaaffdd5fbdd7df7dd,
    0xf5fbffffddeefefafadbb77f7debdeeff96badfffebbf7fefd57e9dffaffadf9eb5fd7fffffffffd77eb,
    0xeeefaffeffefaffefeefd7ffe6edfdffb7f55]

/-- The rows of step 30 that hold more than sources. -/
def step30Keep : ℕ :=
  joinNums
   [0xfedfffdfffffbdeefbafebff7fdfaffdafff77fad56afabfb5fffeaaaddff6ddffba97fbb5f77fb55555,
    0xfaa7fbefada7bbf7bfeeddfadfeebeaeb9fbfb75fddfbf9fffdafabefbbf7edfbeabafbfafaafffffafe,
    0xfebffefeffffbf7bffefef7dbf7dfff7aeebff]

/-- The rows of step 31 that hold more than sources. -/
def step31Keep : ℕ :=
  joinNums
   [0xddf7fdffdfbfdb7def7fdffdeedfbdb7f5efebfffbefb67ffeaea9fbefefffe7f9fb9ff755f7ff7fd775,
    0xfdbf7ff6e5d7dd6fdf79fefebb7feffbbeddffb9f79df9fddf5fefff5ddfbdbbffbde6efbffeefebef7b,
    0xeebffffffffb9febefefbef77faff]

/-- The rows of step 32 that hold more than sources. -/
def step32Keep : ℕ :=
  joinNums
   [0xfefefffbfffffffffffffffbbbffffffffffffbeffaafeffffebffffffffffbffeffafffffffaebfffff,
    0xbbbffffbeeffffefffafefefffbbffbeebfffbffffbffffffffffeffeefffbffbfeffefefbfbfbfeeebe,
    0xfaeefffffafebeaeebffbafffbfeffbbab]

/-- The rows of step 33 that hold more than sources. -/
def step33Keep : ℕ :=
  joinNums
   [0xbddfffd9fdf7fbdfdbb7faf7f5efb7fdffdf7ff6fbfdfeb7f7ffdddff7f7e7ef7c7fc7fefdcbeb5fff7f,
    0xb7eddf7cf3eddee2fffffb6ffdffbdfdf7dffddeff7f6f9efffdf77e7ffeffeded9f6db6afbfb5cf7fdf,
    0xbbaeffffddfdffff6bfeff7b7d6fbfef7f7f6df7efffbfdfc3c7effdf7ff77dfbefffdf5fb7efef6f7f]

/-- The rows of step 34 that hold more than sources. -/
def step34Keep : ℕ :=
  joinNums
   [0xfffffaabbdffffff5fff7fdffebf7dfffed7fd7ffdf7fdfabbffeefd6fffeaeefa755f55abf77b7fd7d5,
    0xeaaeffffffedf6ffafeafeffdf96fffff57ff9fedfe5ab9ebfaabfebfe7bfafaffffbabef5fffff97ff5,
    0xffefbbbefafffefdbaa]

/-- The rows of step 35 that hold more than sources. -/
def step35Keep : ℕ :=
  joinNums
   [0xeabbabfaefbfafdfeabb96bbdffbbfbbbf9aebbaeeafffef783bffafbba1eae5abbbfc17ffdffef3fd75,
    0xafffddefebdfbf7e07e9f6bee7ed7fddfeeb7fa7f4e4fdc6b8efbf1f0f7f5cfcfeffb5fef3feaeee7eef,
    0x3fffbbbefffffefbefffe]

/-- The rows of step 36 that hold more than sources. -/
def step36Keep : ℕ :=
  joinNums
   [0xafeffaebfefffffffffffefefffebabbbaffffffbfffbfbbfffffbeffffffbeffffeaefefbffffefffff,
    0x3efffbeffffffebbbbfebfefebf]

/-- The rows of step 37 that hold more than sources. -/
def step37Keep : ℕ :=
  joinNums
   [0xfffdbfbbbabafdb7eefebfebbebfbbfffdddfeeebfdff7fff7ffffff7fefdffffaffebbffffbfbfdffff,
    0x3efedfffeefbf7b6efbdedbff76effbbfff6fb7fbbf7f]

end KnightMoveScan

end Knot
