/-
Checked triangle moves: the states of the run from the drawing to the first position.
-/
import Canon.Lemmas.Knot.CompanionChain.Basic
import Canon.Lemmas.Knot.ConwayStartPolygon

/-!
# The states of the run from the drawing to the first position

## Main definitions

* `Knot.CompanionChain.conway0` to `Knot.CompanionChain.conway8`: the states between the parts.
-/

open Knot.PolygonChain

namespace Knot.CompanionChain

/-- The first state of the run from the drawing to the first position. -/
def conway0 : List (List Point) := [List.ofFn ConwayStartPolygon.vertex]

/-- The state after part 1 of the run from the drawing to the first position. -/
def conway1 : List (List Point) :=
  [[vertex (-94050) 1244386 (-984808), vertex 5403904 (-105754) 1946208,
    vertex 2400574 1804506 (-1661550), vertex (-120384) 1107700 (-130834),
    vertex 884906 417582 (-1365606), vertex 830566 1674926 (-479446),
    vertex 386650 2095016 (-444752), vertex 289256 267938 (-1184612),
    vertex 3535026 686774 (-906642), vertex 180994 1172908 (-204402), vertex 209418 1264868 33022,
    vertex 775808 203566 (-1522356), vertex 1687048 (-872784) (-610280),
    vertex 626164 1138214 (-894520)]]

/-- The state after part 2 of the run from the drawing to the first position. -/
def conway2 : List (List Point) :=
  [[vertex 366168 601502 (-422598), vertex 766194 1297890 211090, vertex 637450 975194 (-370348),
    vertex 387904 424270 150480, vertex 479028 1524028 (-1101430),
    vertex 350702 1750584 (-2240898), vertex 339416 377454 490314, vertex 548834 1320462 (-474430),
    vertex 176396 842688 (-538802), vertex 617386 850212 (-390412),
    vertex 131252 1253164 (-555522), vertex 777898 680086 (-667546), vertex 233244 744458 333146]]

/-- The state after part 3 of the run from the drawing to the first position. -/
def conway3 : List (List Point) :=
  [[vertex 448514 778316 130416, vertex 1285350 (-465234) 500346, vertex 448932 457710 (-20482),
    vertex 824296 1035386 (-300542), vertex (-64372) 894520 10450, vertex 1020756 536294 (-221540),
    vertex 271282 99066 (-474848), vertex 435974 767030 10032, vertex 856482 814682 (-1093488),
    vertex 535876 431794 (-90706), vertex 389576 716034 341506, vertex 703076 1008634 (-362406),
    vertex 786676 73150 552596, vertex 354046 711436 (-700150)]]

/-- The state after part 4 of the run from the drawing to the first position. -/
def conway4 : List (List Point) :=
  [[vertex (-492169) 349644 1692769, vertex 949422 900907 468042, vertex (-364078) 151734 1250656,
    vertex 457494 601750 163699, vertex 654065 921536 1030935, vertex (-224577) 105852 526608,
    vertex (-61322) 869662 513807, vertex 924400 472170 990222, vertex (-355065) 443393 (-973940),
    vertex 522872 593691 1090451, vertex 1234354 1384416 1078022, vertex 424048 538567 (-71635)]]

/-- The state after part 5 of the run from the drawing to the first position. -/
def conway5 : List (List Point) :=
  [[vertex (-76912) (-310156) 348194, vertex (-611952) (-108262) 227392,
    vertex (-223212) (-247456) 298034, vertex (-84436) (-248710) (-159676),
    vertex 245366 112860 (-252472), vertex (-316008) (-451858) 472340,
    vertex 232408 647064 (-334400), vertex 42218 44726 (-223630),
    vertex (-798798) (-2191992) 650408, vertex (-119130) (-691790) (-508288),
    vertex (-321442) (-40546) 58520, vertex 1440010 (-1231428) 154660,
    vertex (-124564) (-202312) (-379962), vertex (-194788) (-180994) 198968,
    vertex 183920 (-316008) 351538, vertex (-12540) 43472 (-422180)]]

/-- The state after part 6 of the run from the drawing to the first position. -/
def conway6 : List (List Point) :=
  [[vertex (-33831) 866223 313240, vertex (-2668069) (-751430) (-1488084),
    vertex (-1729027) (-296247) (-1293159), vertex 497756 345927 (-87575),
    vertex (-8388774) (-2996089) (-3329156), vertex 576895 1144144 551791,
    vertex (-836094) 11016 (-669974), vertex 385336 121181 (-36594),
    vertex (-839908) 929546 (-13817), vertex (-1712522) (-34998) (-48794),
    vertex (-10948) 835780 (-153390), vertex 693633 1170541 561174,
    vertex (-1220303) 223361 (-221131), vertex 174365 299070 (-415006),
    vertex (-82931) 606097 (-497285)]]

/-- The state after part 7 of the run from the drawing to the first position. -/
def conway7 : List (List Point) :=
  [[vertex (-448558) (-197264) (-10498561059), vertex 402849 (-891280) 8406163250,
    vertex 851669 (-7478) (-208022), vertex (-848140) (-260275) 324980,
    vertex (-1298997) 43513 (-6955558385), vertex 974209 826683 525920080,
    vertex (-277715) 0 (-13786117412), vertex 503034 (-569976) 551715928,
    vertex 521007 (-6883) (-128716), vertex 741393 253055 (-138903), vertex 741393 253055 27672,
    vertex (-496458) 220181 (-9106481599), vertex (-1007970) 233923 (-1858296193),
    vertex (-1205026) (-7409) (-153636), vertex 133437 217078 (-14678364956),
    vertex 865041 586212 8035960779, vertex (-1193286) 0 (-9712110022),
    vertex (-825035) (-333700) 2702355788, vertex 932449 (-421489) (-6271794219),
    vertex 265175 (-601993) 142554, vertex (-425533) 0 (-13837802459),
    vertex 1095218 816511 8435162303]]

/-- The state after part 8 of the run from the drawing to the first position. -/
def conway8 : List (List Point) :=
  [[vertex (-1193286) 0 (-9712110022), vertex (-2365260) (-682148) (-900000),
    vertex (-2365260) (-682148) 900000, vertex (-825035) (-333700) 2702355788,
    vertex (-97617) (-118845) 900000, vertex (-97617) (-118845) (-900000),
    vertex 932449 (-421489) (-6271794219), vertex 1812796 (-1664231) (-900000),
    vertex 1812796 (-1664231) 900000, vertex 265175 (-601993) 5174990450,
    vertex 38846 (-156246) 900000, vertex 38846 (-156246) (-900000),
    vertex 117715 (-473473) (-2700000), vertex (-425533) 0 (-19064866930),
    vertex 519283 507284 (-2700000), vertex 1759884 1719219 (-900000),
    vertex 1759884 1719219 900000, vertex 519283 507284 2700000, vertex 1095218 816511 11621444034,
    vertex 284146 283892 2700000, vertex 93768 93684 900000, vertex 93768 93684 (-900000),
    vertex (-448558) (-197264) (-10498561059), vertex 8007 (-192284) (-900000),
    vertex 8007 (-192284) 900000, vertex 402849 (-891280) 8406163250,
    vertex 1891946 (-1573895) 900000, vertex 1891946 (-1573895) (-900000),
    vertex 851669 (-7478) (-10595797784), vertex (-132067) (-63907) (-900000),
    vertex (-132067) (-63907) 900000, vertex (-848140) (-260275) 3791315421,
    vertex (-2433646) (-369939) 900000, vertex (-2433646) (-369939) (-900000),
    vertex (-1298997) 43513 (-6955558385), vertex 116438 531162 (-2700000),
    vertex 38425 175283 (-900000), vertex 38425 175283 900000, vertex 974209 826683 4215153445,
    vertex 1826303 1654407 900000, vertex 1826303 1654407 (-900000),
    vertex 746836 676542 (-2700000), vertex (-277715) 0 (-18993658474),
    vertex 355594 (-462339) (-2700000), vertex 117346 (-152572) (-900000),
    vertex 117346 (-152572) 900000, vertex 503034 (-569976) 4421902458,
    vertex 170176 (-57303) 900000, vertex 170176 (-57303) (-900000),
    vertex 521007 (-6883) (-1860588310), vertex 741393 253055 (-400000000),
    vertex 244660 83508 (-900000), vertex 244660 83508 900000, vertex 741393 253055 400000000,
    vertex 227472 83052 900000, vertex 227472 83052 (-900000),
    vertex (-496458) 220181 (-9106481599), vertex (-1007970) 233923 (-1858296193),
    vertex (-1205026) (-7409) (-5577282567), vertex 133437 217078 (-14678364956),
    vertex 1966999 1478363 (-900000), vertex 1966999 1478363 900000,
    vertex 865041 586212 8035960779, vertex (-22086) 105860 900000,
    vertex (-22086) 105860 (-900000), vertex (-66927) 320787 (-2700000)]]

end Knot.CompanionChain
